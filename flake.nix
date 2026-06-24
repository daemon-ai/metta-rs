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
  };

  outputs =
    {
      nixpkgs,
      flake-utils,
      crane,
      fenix,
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

        src = lib.cleanSource ./.;

        isX86 = lib.elem pkgs.stdenv.hostPlatform.parsed.cpu.name [
          "i686"
          "x86_64"
        ];
        rustFlags = lib.optionalString isX86 "-C target-feature=+aes,+sse2";

        commonArgs = {
          inherit src;
          pname = "metta-rs-workspace";
          version = "0.1.0";
          strictDeps = true;
          cargoExtraArgs = "-p metta-rs -p metta-rs-harness";
        }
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
      in
      {
        packages = {
          default = metta-rs-workspace;
          inherit metta-rs-workspace;
        };

        checks = {
          inherit metta-rs-workspace;
        };

        devShells.default = craneLib.devShell (
          {
            checks = {
              inherit metta-rs-workspace;
            };
            packages =
              [
                rustToolchain
                fenix.packages.${system}.rust-analyzer
                pkgs.pkg-config
                # Native build tooling for -sys crates pulled in transitively
                # (e.g. libz-ng-sys via pathmap's `serialization` feature).
                pkgs.cmake
                pkgs.stdenv.cc
              ]
              ++ lib.optionals (lib.hasAttr "cargo-deny" pkgs) [
                pkgs.cargo-deny
              ]
              ++ lib.optionals (lib.hasAttr "cargo-nextest" pkgs) [
                pkgs.cargo-nextest
              ];
          }
          // lib.optionalAttrs (rustFlags != "") {
            RUSTFLAGS = rustFlags;
          }
        );
      }
    );
}
