{
  description = "MORK-backed MeTTa Rust workspace";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    crane.url = "github:ipetkov/crane";

    fenix = {
      url = "github:nix-community/fenix";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    pathmap-src = {
      url = "github:Adam-Vandervorst/PathMap/27d9b093f6a7bc48caf729b41771eef1c8d2cde2";
      flake = false;
    };

    mork-src = {
      url = "github:trueagi-io/MORK/1adcd976d128a660e63f3821de3a14a5bf601677";
      flake = false;
    };

    hyperon-src = {
      url = "github:trueagi-io/hyperon-experimental/3f76dc460da6961f57f69f6c3e550c59c74ada83";
      flake = false;
    };
  };

  outputs =
    {
      nixpkgs,
      flake-utils,
      crane,
      fenix,
      pathmap-src,
      mork-src,
      hyperon-src,
      ...
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };
        lib = pkgs.lib;

        rustToolchain = fenix.packages.${system}.latest.withComponents [
          "cargo"
          "clippy"
          "rust-src"
          "rustc"
          "rustfmt"
        ];

        craneLib = (crane.mkLib pkgs).overrideToolchain rustToolchain;

        baseSrc = lib.cleanSource ./.;

        isX86 = lib.elem pkgs.stdenv.hostPlatform.parsed.cpu.name [
          "i686"
          "x86_64"
        ];
        rustFlags = lib.optionalString isX86 "-C target-feature=+aes,+sse2";

        nativeBuildInputs = [
          pkgs.pkg-config
          # Native build tooling for -sys crates pulled in transitively
          # (libz-ng-sys via PathMap serialization, jemalloc via PathMap/harness).
          pkgs.cmake
          pkgs.gnumake
          pkgs.stdenv.cc
        ];

        jemallocConfigureEnv = {
          CFLAGS = "-DJEMALLOC_STRERROR_R_RETURNS_CHAR_WITH_GNU_SOURCE";
          CPPFLAGS = "-DJEMALLOC_STRERROR_R_RETURNS_CHAR_WITH_GNU_SOURCE";
          je_cv_strerror_r_returns_char_with_gnu_source = "yes";
        };

        src = pkgs.runCommand "metta-rs-source" { } ''
          cp -R ${baseSrc} "$out"
          chmod -R u+w "$out"
          rm -rf "$out/vendor/PathMap" "$out/vendor/mork" "$out/vendor/hyperon"
          mkdir -p "$out/vendor"
          cp -R ${pathmap-src} "$out/vendor/PathMap"
          cp -R ${mork-src} "$out/vendor/mork"
          cp -R ${hyperon-src} "$out/vendor/hyperon"
          chmod -R u+w "$out/vendor"
          substituteInPlace "$out/vendor/mork/kernel/Cargo.toml" \
            --replace-fail 'pathmap = { workspace = true, features = ["nightly"] }' \
            'pathmap = { workspace = true, features = ["nightly", "jemalloc", "arena_compact"] }'
        '';

        commonArgs = {
          inherit src;
          pname = "metta-rs-workspace";
          version = "0.1.0";
          strictDeps = true;
          inherit nativeBuildInputs;
          cargoExtraArgs = "-p metta-rs -p metta-rs-harness";
        }
        // jemallocConfigureEnv
        // lib.optionalAttrs (rustFlags != "") {
          RUSTFLAGS = rustFlags;
        };

        cargoArtifacts = craneLib.buildDepsOnly commonArgs;

        metta-rs-workspace = craneLib.buildPackage (
          commonArgs
          // {
            inherit cargoArtifacts;
          }
        );

        pathmap-feature-check = craneLib.buildPackage (
          commonArgs
          // {
            src = pathmap-src;
            pname = "pathmap-feature-check";
            cargoLock = ./nix/pathmap.Cargo.lock;
            cargoVendorDir = craneLib.vendorCargoDeps {
              src = pathmap-src;
              cargoLock = ./nix/pathmap.Cargo.lock;
            };
            cargoExtraArgs = "--features nightly,jemalloc,arena_compact";
          }
        );

        morkVendorSrc = pkgs.runCommand "mork-vendor-src" { } ''
          mkdir -p "$out"
          cp -R ${mork-src} "$out/mork"
          cp -R ${pathmap-src} "$out/PathMap"
          chmod -R u+w "$out"
          cp ${./nix/mork.Cargo.lock} "$out/mork/Cargo.lock"
          substituteInPlace "$out/mork/kernel/Cargo.toml" \
            --replace-fail 'pathmap = { workspace = true, features = ["nightly"] }' \
            'pathmap = { workspace = true, features = ["nightly", "jemalloc", "arena_compact"] }'
        '';

        mork-feature-check = craneLib.buildPackage (
          commonArgs
          // {
            src = morkVendorSrc;
            sourceRoot = "mork-vendor-src/mork";
            pname = "mork-feature-check";
            cargoLock = ./nix/mork.Cargo.lock;
            cargoVendorDir = craneLib.vendorCargoDeps {
              src = morkVendorSrc;
              cargoLock = ./nix/mork.Cargo.lock;
            };
            cargoExtraArgs = "-p mork";
          }
        );
      in
      {
        packages = {
          default = metta-rs-workspace;
          inherit metta-rs-workspace;
        };

        checks = {
          inherit metta-rs-workspace;
          inherit pathmap-feature-check;
          inherit mork-feature-check;
        };

        devShells.default = craneLib.devShell (
          {
            checks = {
              inherit metta-rs-workspace;
              inherit pathmap-feature-check;
              inherit mork-feature-check;
            };
            packages =
              [
                rustToolchain
                fenix.packages.${system}.rust-analyzer
              ]
              ++ nativeBuildInputs
              ++ lib.optionals (lib.hasAttr "cargo-deny" pkgs) [
                pkgs.cargo-deny
              ]
              ++ lib.optionals (lib.hasAttr "cargo-nextest" pkgs) [
                pkgs.cargo-nextest
              ]
              # Phase 11 profiling tooling: CPU profilers (flamegraphs). `samply`
              # needs no kernel perf-event privileges (a good sandbox fallback);
              # `perf` + `cargo-flamegraph` are added when available.
              ++ lib.optionals (lib.hasAttr "samply" pkgs) [
                pkgs.samply
              ]
              ++ lib.optionals (lib.hasAttr "cargo-flamegraph" pkgs) [
                pkgs.cargo-flamegraph
              ]
              ++ lib.optionals (lib.hasAttr "perf" pkgs) [
                pkgs.perf
              ];
          }
          // jemallocConfigureEnv
          // lib.optionalAttrs (rustFlags != "") {
            RUSTFLAGS = rustFlags;
          }
        );
      }
    );
}
