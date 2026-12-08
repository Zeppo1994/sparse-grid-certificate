# Sparse grids corrected by digital nets

Lean formalization of the 8 December 2026 manuscript by Bernd Käßemodel, Sebastian Neumayer, and Tino Ullrich. The section and theorem references follow the PDF generated at 08:47 CET with SHA-256 `4e51d2f9e221e3411a3c1c9c5e155b0488ea8fd35dcf2912e6914a57638f3fdd`.

## Start with the manuscript

Import [`SparseGridCertificate`](SparseGridCertificate.lean) to access the full certificate. The links below follow the order of the paper. The [manuscript correspondence](PAPER_TO_LEAN.md) lists the supporting declarations.

| Manuscript | Lean entry points |
| --- | --- |
| §1 · Main sampling theorem | [`manuscriptSparseGridRecovery`](SparseGridCertificate/Recovery.lean#L47) gives the Haar and blended recovery bounds and the optimal sampling order in one statement for every dimension at least two. |
| §2 · Function spaces and hierarchical decompositions | [`mixedSobolevNorm`](SparseGridCertificate/MixedSobolev.lean#L42), [`exists_tensorSamplingSquare_bound`](SparseGridCertificate/TensorSamplingSquare.lean#L84), and [`exists_torusTensorHaarSquare_mixedSobolev_bound`](SparseGridCertificate/HaarTheory.lean#L46) |
| §3 · Net-corrected sparse grids | [`hammersleyDyadicCellAverage_stepTable`](SparseGridCertificate/HammersleyQuadrature.lean#L50), [`whitney_tile_partition`](SparseGridCertificate/WhitneyTiles.lean#L159), and [`planarHaarRecovery`](SparseGridCertificate/Theorem1.lean#L23) |
| §4 · Extension to more than two variables | [`faureSharedHaarRecovery`](SparseGridCertificate/TheoremSection5.lean#L47) |
| §5 · Arbitrary smoothness via trigonometric interpolation | [`tensorTrigResidual`](SparseGridCertificate/Theorem20.lean#L11) for Proposition 21, [`faureSharedOptimalSamplingRate`](SparseGridCertificate/TheoremSection5.lean#L110) for the higher-dimensional sampling rate in Corollary 22, and [`manuscriptSmoothRecovery`](SparseGridCertificate/SmoothRecovery.lean#L162) for Remark 24 |
| §6 · Numerical experiments | [`rank_torusHyperbolicHaarProjection`](SparseGridCertificate/HaarAnalysisHaarRank.lean#L71), [Weierstrass regularity](SparseGridCertificate/WeierstrassSubcritical.lean), and [the 48-term truncation bound](SparseGridCertificate/WeierstrassTest.lean#L230) |
| Appendix A · Tools from Fourier analysis | [Rectangular Peetre estimates](SparseGridCertificate/TensorPeetreEuclidean.lean), [strong maximal estimates](SparseGridCertificate/TensorStrongMaximalSequence.lean), and [the vector-valued Peetre inequality](SparseGridCertificate/TensorStrongPeetreCountable.lean) |

## Verify

With Git and elan installed, run the verification script from the certificate directory.

```sh
./scripts/verify.sh
```

The script uses the frozen Lake manifest, fetches the pinned dependencies, applies the compatibility patches, obtains the Mathlib cache for the certificate’s imports, and runs the build and axiom audit.

| Dependency | Pin |
| --- | --- |
| Lean | `v4.37.0-rc2` |
| Mathlib | `9f5e3ee2890d150b4b0cd169c90365256c03287b` |
| Tau Ceti | `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` |
| Lean-FunctionSpaces | `59abbcfafca51e9cbd2ec49e08950e8aa16d2644` |
| HarmonicAnalysis | `c48172c3b93fabe0ba1042d157e7dacee17d1972` |
| BanachProbability | `89b3cc6bdbe36fcc8455026f165e8ab6563beca9` |

The audit checks public statement types and examines transitive axioms of the imported certificate, Tau Ceti, Lean-FunctionSpaces, HarmonicAnalysis, and BanachProbability declarations, including private helpers. It allows `propext`, `Classical.choice`, and `Quot.sound`.

## Layout

- `SparseGridCertificate/` contains the Lean modules. `SparseGridCertificate.lean` is the public import.
- `CertificateAudit.lean` checks the public claims and their transitive axioms.
- `patches/` contains only the changes applied to the pinned dependencies. [Third-party notices](THIRD_PARTY_NOTICES.md)
- `scripts/verify.sh` is the local verification entry point. The GitHub workflow invokes the same script when this directory is used as a repository root.
- `.lake/` contains dependency checkouts, intermediate build files, and local logs. Git ignores it.

The layout follows the [Brownian sheet certificate](https://github.com/Zeppo1994/brownian-sheet-certificate).
