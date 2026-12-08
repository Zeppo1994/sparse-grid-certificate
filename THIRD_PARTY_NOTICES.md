# Third-party dependencies

The exact dependency revisions are recorded in [lake-manifest.json](lake-manifest.json). Lake fetches these dependencies independently. The [compatibility patches](patches/) adapt four pinned dependencies to the certificate's Lean and Mathlib versions. The upstream licenses apply to the patched files. The patches identify their changes relative to the pinned upstream sources. See the [Apache 2.0 license text for the patches](patches/LICENSE-APACHE).

| Dependency | Upstream license |
| --- | --- |
| Mathlib | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/master/LICENSE) |
| Tau Ceti | [Apache-2.0](https://github.com/TauCetiProject/TauCeti/blob/main/LICENSE) |
| Lean-FunctionSpaces and ApproximationSpaces | [Apache-2.0](https://github.com/mario-ullrich/Lean-FunctionSpaces/blob/main/LICENSE) |
| HarmonicAnalysis | [Apache-2.0](https://github.com/vltanh/lean4-harmonic-analysis/blob/main/LICENSE) |
| BanachProbability | [Apache-2.0](https://github.com/vltanh/lean4-banach-probability/blob/main/LICENSE) |
