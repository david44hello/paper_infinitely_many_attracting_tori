# Novaes and Pereira's (2025) Torus Version of Hilbert's 16th Problem Has No Finite Bound: One 3D Polynomial Vector Field Has Infinitely Many Attracting Tori

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/KDDCC.KBRQL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25741669  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25741668

## Abstract

Novaes and Pereira asked, as an extension of Hilbert's 16th problem, whether the number of normally hyperbolic invariant tori of codimension one of a polynomial vector field is bounded in terms of its degree. We prove that in every Euclidean space of dimension at least three there is no such bound once the degree is large enough. A single polynomial vector field of degree at most $159$ in three-dimensional space has infinitely many nested invariant two-dimensional tori in a bounded region, alternately attracting and repelling, and they accumulate on an invariant torus. For almost every value of a parameter in the construction, all sufficiently late tori of the sequence are smooth, the motion on each of them is smoothly conjugate to a linear flow with Diophantine frequencies, and the attraction or repulsion dominates the motion along the torus to every finite order. In each higher dimension there is likewise a single polynomial vector field with infinitely many smooth attracting invariant tori of codimension one. A second construction gives infinitely many smooth attracting tori for polynomial vector fields without equilibria, on the three-dimensional sphere and in three-dimensional space. The mechanism is a second-order averaged drift that has a simple zero in each of infinitely many frequency intervals.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_infinitely_many_attracting_tori/tree/main/lean (checked with `lake comparator` and `nanoda` 0.4.32).

Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1(c), and Corollary 1.2 of version 1 of the paper are proved in Lean 4 using Mathlib alone, with no `sorry` in the proof library (`AttractingTori/` and `RegistrySolution.lean`; `RegistryChallenge.lean` holds only the four open challenge declarations compared by `lake comparator`) and no custom axioms.

The Lean construction selects one parameter. Two further claims in the paper fall outside these four statements. For almost every parameter, all sufficiently late tori are smooth, carry Diophantine linear flows up to smooth conjugacy, and satisfy absolute normal hyperbolicity at every finite order simultaneously. For every parameter in the interval and each fixed positive order, all sufficiently late tori satisfy absolute normal hyperbolicity at that order.

See [lean/README.md](lean/README.md) for the statement summary, scope notes, and verification instructions (`bash scripts/check.sh` and `lake --no-cache comparator`), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) for a module-by-module walkthrough, and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv) for the theorem mapping.

## Contents

- `paper/infinitely_many_attracting_tori_v1.pdf`: the paper (v1, 13 pages).
- `paper/infinitely_many_attracting_tori_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of Theorem 1.1(a)–(c) and Corollary 1.2 (v1).
- `LICENSE`: copyright and license terms.
- `SHA256SUMS`: checksums of the files.
- `timestamps/`: cryptographic timestamp proofs (`v1/` for the paper, `lean_v1/` for the Lean 4 formalization).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_infinitely_many_attracting_tori/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_infinitely_many_attracting_tori/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 06:35:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982118** (`2026-12-29 06:37:17 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_infinitely_many_attracting_tori/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_infinitely_many_attracting_tori/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (46 files: Lean 4 formalization in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 16:22:14 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 16:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
