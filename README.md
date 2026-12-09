# Preliminary Analysis of P3CDA (arXiv:2607.12288v1 & chengqi1223/P3CDA) and Candidate Pairing-Free Variant SF-P3CDA [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, scope notes, and local simulation numbers below represent preliminary academic analysis that may contain errors; the C11 benchmark is our own local Ed25519 subgroup simulation rather than an execution of the original authors' MIRACL Core BN254 codebase, and the Lean 4.31.0 modules check simplified algebraic and finite-predicate identities rather than verifying the full protocol. Corrections and feedback from the original authors and the community are welcome via GitHub issues.

[![Lean CI](https://github.com/Tongji708A/verified-sf-p3cda/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sf-p3cda/actions/workflows/lean_action_ci.yml)

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, reference source code, any applicable patent rights, and academic credit for the analyzed scheme—*P3CDA: Privacy-Preserving and Provably Secure Cross Domain Authentication Scheme for Internet of Drones* ([arXiv:2607.12288v1](https://arxiv.org/abs/2607.12288) and official repository [`chengqi1223/P3CDA`](https://github.com/chengqi1223/P3CDA)) by Chengqi Hou, Beibei Li, Ziqing Zhu, Yang You, and Licheng Wang—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort by Hao Xu (College of Electronic and Information Engineering, Tongji University, `hxu@tongji.edu.cn`) provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational discussion only. It claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for operational UAV or avionics deployment.

---

## Overview

This repository archives a revised preliminary working note ([`paper/SF-P3CDA-Preliminary-Draft.pdf`](paper/SF-P3CDA-Preliminary-Draft.pdf)), a self-contained single-core C11 algebraic simulation ([`experiments/sf_p3cda_eval.c`](experiments/sf_p3cda_eval.c)), and twenty-eight supporting Lean 4.31.0 algebraic declarations ([`VerifiedSFP3CDA/`](VerifiedSFP3CDA)) examining **P3CDA** (`arXiv:2607.12288v1`) and its official BN254 C11 / ProVerif repository ([`chengqi1223/P3CDA`](https://github.com/chengqi1223/P3CDA)).

Comparing the preprint text against the authors' shipped code shows that **three gaps in the printed manuscript are already resolved and documented in the authors' official C11 repository** (see `PROTOCOL.md` in `chengqi1223/P3CDA`), while **two algebraic observations apply to both the manuscript and the official C11 implementation**:

1. **Absence of two-key forward secrecy (`ATK-2`, manuscript and official C11 code)**: Cross-domain key derivation combines two static-ephemeral Diffie-Hellman terms (`K_1 = psk_k R_B` and `K_2 = sk_j R_A`) without an ephemeral-ephemeral `r_A r_B G` term. Under drone-only compromise (Section III-C of `arXiv:2607.12288v1`), past session keys remain protected under ECCDH; however, when both long-term keys `(psk_k, sk_j)` are compromised after session completion, past session keys are recoverable from recorded wire points `(R_A, R_B)` without `(r_A, r_B)`, contradicting the two-key forward-secrecy claim in Section VI-C5.
2. **Chameleon key-cancellation collisions from stored `r_root` (`ATK-3b`, manuscript and official C11 code)**: Both the manuscript and `ta_record` in `p3cda.c` retain the chameleon root exponent `r_root` for future updates while multiplying `(K + PK_pub)` by a single challenge scalar `h`. A privileged insider who reads `r_root` from TA storage without knowing `sk_pub` can set `K* = u G - PK_pub` and `r* = r_root - h* u mod p` to obtain valid `ch_recover` openings of `h_root` for arbitrary subtree roots and validity periods (note that standalone DEA login still requires the drone's signing key `sk_i` and, in `p3cda.c`, synchronized `dea_record` parameters).

As a constructive exploration, the working note also describes **SF-P3CDA**, a candidate pairing-free variant over the 256-bit prime-order Ed25519 subgroup `G_L` combining a four-term NAXOS-style Diffie-Hellman schedule (`K_0 = r_A r_B G`), PRF-derived stateless chameleon trapdoors with separated key coefficients (`h_root = r G + K + e * PK_pub`), and Schnorr slot tokens with single-frame delta-bitmap revocation.

---

## Claim Status After Second Review

| Claim | Status after second review | True scope |
|---|---|---|
| `ATK-1a/b` (1-`Corrupt` impersonation vs. Theorem 1) | **Narrowed (Overstated in v1)** | **Proof-definition omission, not a standard CK/eCK protocol break.** Line 413 of `arXiv:2607.12288v1` omits the standard CK/eCK peer-corruption exclusion for unpartnered sessions, and Game `G_4` analyzes random guessing rather than active impersonation with a stolen key. Standard CK/eCK exclude such sessions as non-fresh, and the same literal game affects `SF-P3CDA` identically (`1000/1000`). Basic KCI holds in `P3CDA`. |
| `ATK-1c` (`SessionStateReveal` on `(r_A, r_B)`) | **Withdrawn (Refuted)** | **Removed from active claims.** `SessionStateReveal` is not in the paper's query list (lines 384–404); revealing one party's ephemeral leaves an unsolved ECCDH term; revealing both partner ephemerals violates CK/eCK freshness. |
| `ATK-2` (Post-compromise forward secrecy) | **Confirmed (Narrowed to 2-key compromise)** | **Applies to both manuscript and `chengqi1223/P3CDA` when both `(psk_k, sk_j)` leak** (Section VI-C5, line 577), because `K_1 = psk_k R_B` and `K_2 = sk_j R_A` need neither `r_A` nor `r_B`. One-sided drone-only compromise (Section III-C, line 201) retains ECCDH forward secrecy. |
| `ATK-3a` (Insider `sk_pub = w - h_i r_DA`) | **Confirmed (Manuscript text only)** | **Confined to manuscript Section V-C (line 301) and Section VI-C8 (line 587)**, which place `{r_DA, P_i, w}` in the insider's view. Already mitigated in `chengqi1223/P3CDA` (`p3cda.c` lines 167–168 wipes `rda` and `w`; `ta_record` omits both fields). |
| `ATK-3b` (`r_root` key-cancellation chameleon collision) | **Confirmed (Collision scope clarified)** | **Applies to both manuscript and `chengqi1223/P3CDA` (`p3cda.c` line 149, `chameleon.c` lines 26–35).** Reading `ta_record.rroot` without `sk_pub` yields valid `ch_recover` collisions `K* = u G - PK_pub`, `r* = r_root - h* u`. Does not by itself forge `sigma_1` under `sk_i`. |
| `ATK-4a` (Batch sibling tokens surviving revocation) | **Confirmed (Manuscript §V-F only)** | **Confined to printed Section V-F (lines 352–357)**, where deleting only the reported scalar `z_1` lets `m - 1` sibling tokens (`93.75%` of the batch at `m = 16`) self-update publicly via Step 4 until individual expiry `t_r`. Already resolved and documented in `chengqi1223/P3CDA` (`p3cda.c` line 563, `dea_revoke_next`, `PROTOCOL.md` lines 88, 126), where `0/8000` tokens survive at the cost of `O(m)` sequential updates and `O(m * h)` survivor witness updates. |
| `ATK-4b` (Single-pad Merkle sibling XOR linkage) | **Confirmed (Manuscript §V-D only, `N >= 8`)** | **Confined to printed line 310 for tree sizes `N >= 8`**, where single-pad masking preserves pairwise sibling XORs across distinct adjacent single-leaf logins (e.g., leaves `0` and `1`). Already resolved in `chengqi1223/P3CDA` via index-separated `proof_seed` (`p3cda.c` lines 235–238, 319–322). |
| `ATK-4c` (`T_6` vs. `T_4` in drone `h_4` check) | **Narrowed (Manuscript typo)** | **Typographical slip on line 345 of `arXiv:2607.12288v1`.** Game `G_6` (line 493), `P3CDA.pv` (lines 148, 165), and `p3cda.c` (`hash_h4`, lines 465–468, 553) all consistently use `T_4`. |

---

## Repository Contents & Actual Artifact Scope

- **Manuscript & Sources**: [`paper/SF-P3CDA-Preliminary-Draft.pdf`](paper/SF-P3CDA-Preliminary-Draft.pdf), [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_sf_p3cda_eval.pdf`](paper/figures/fig_sf_p3cda_eval.pdf).
- **Local C11 Simulation & Plotting Script**: [`experiments/sf_p3cda_eval.c`](experiments/sf_p3cda_eval.c), [`experiments/plot_sf_p3cda.py`](experiments/plot_sf_p3cda.py), [`experiments/benchmark_results.json`](experiments/benchmark_results.json).
- **Lean 4.31.0 Algebraic Modules**: [`VerifiedSFP3CDA/`](VerifiedSFP3CDA) and [`VerifiedSFP3CDA/Audit/Axioms.lean`](VerifiedSFP3CDA/Audit/Axioms.lean).

### What the C11 Harness Actually Measures
[`experiments/sf_p3cda_eval.c`](experiments/sf_p3cda_eval.c) is a self-contained native C11 simulation over the 256-bit prime-order Ed25519 subgroup `G_L`. It **does not** compile, link, or execute the original authors' MIRACL Core BN254 C11 code (`chengqi1223/P3CDA`); instead, it models the protocol's scalar and group equations over `G_L` (using the prime-order discrete-log relation `(y + x) * w == Acc` to model accumulator membership and witness updates on the same curve). Specifically:
- It separates **manuscript-only equations** (`ATK-3a` with stored `{r_DA, w}`, `ATK-4a` single-element deletion, `ATK-4b` single-pad sibling masking on distinct adjacent leaves `0` and `1` at `N = 16`) from **official C repository behavior** (`dea_revoke_next` deleting all `m` tokens -> `0/8000` surviving; `proof_seed` index-separated masking -> `0/1000` XOR matches).
- It verifies empirically that under line 413's literal 1-`Corrupt` predicate without peer exclusion, active impersonation succeeds `1000/1000` on **both** `P3CDA` and `SF-P3CDA`, confirming that `ATK-1a/b` is a freshness-definition omission rather than a protocol vulnerability.
- The `0/1000` checks for `SF-P3CDA` (and one-sided `P3CDA` forward secrecy / basic KCI) are **key-schedule and linear-cancellation regression sanity checks** (confirming that omitting an uncompromised Diffie-Hellman component or applying `K* = u G - PK_pub` fails verification), not computational attacks against Gap-CDH or Schnorr signatures.
- Wire byte comparisons use exact payload sizes from `wire.c` in `chengqi1223/P3CDA` (`267 + 235 = 502 B` for CDA, vs. `432 B` analytical in the paper; `210 B` per signed `rev_update`, i.e., `1,680 B` for `m = 8`) alongside byte serializers for `SF-P3CDA` (`202 + 136 = 338 B` for CDA; `82 + 2m B` for `Delta_rev`, i.e., `98 B` for `m = 8`).

### What the Lean 4.31.0 Files Actually Check
The four modules under [`VerifiedSFP3CDA/`](VerifiedSFP3CDA) contain `28` zero-`sorry` theorems pinned to `Lean 4.31.0` and `mathlib v4.31.0`. They verify **abstract algebraic identities and finite-state predicates** over `CommRing`, `Field`, `Fin k -> Bool`, and list/boolean maps—**not** full cryptographic protocol models, elliptic-curve groups, random oracles, session partnering, or game-based reductions. To preserve continuous-integration build compatibility without altering theorem signatures, the original December 2026 `.lean` files are kept unchanged; several theorem identifiers reflect historical v1 labels whose scope was narrowed or withdrawn in this revision:

| Lean Module | Checked Algebraic / Finite-Model Content | Historical Identifier Scope Notes |
|---|---|---|
| [`CKFreshnessAndPFSBreak.lean`](VerifiedSFP3CDA/CKFreshnessAndPFSBreak.lean) | Commutative-ring 2-DH and 4-DH product equalities, field multiplication bijectivity `rB -> rA * rB` for `rA != 0`, and 3-boolean predicate `accepted /\ !revealed /\ corruptCount <= 1`. | `p3cda_freshness_permits_one_corrupt` and `p3cda_atk1a_*`/`atk1b_*` reflect the literal line-413 predicate omission (`ATK-1a/b`), not standard CK/eCK. `p3cda_atk1c_ephemeral_reveal_total_break` is ring commutativity retained only for build compatibility (`ATK-1c` is withdrawn). |
| [`InsiderMasterKeyAndChameleonBreak.lean`](VerifiedSFP3CDA/InsiderMasterKeyAndChameleonBreak.lean) | Ring identities `(hi * rDA + skTA) - hi * rDA = skTA`, key-cancellation `(rroot - h*u) + h*((u - skTA) + skTA) = rroot`, non-cancellation `(e - 1) * skTA != 0` for `e != 1`, and 2-fork linear extraction `(r2 - r1)*(e1 - e2)^(-1) = skTA`. | `p3cda_atk3a_*` applies only to the manuscript's `{r_DA, P_i, w}` view (already wiped in `p3cda.c`). `p3cda_atk3b_*` checks the `ch_recover` exponent identity. |
| [`RevocationBypassAndBitmapSoundness.lean`](VerifiedSFP3CDA/RevocationBypassAndBitmapSoundness.lean) | Field witness update `(y + xr) * ((z0 - xr)^(-1) * ((y + xr)^(-1)*Acc - (y + z0)^(-1)*Acc)) = (y + z0)^(-1)*Acc`, list membership bitmap updates, and linear arithmetic bounds. | `p3cda_atk4a_*` applies only to manuscript Section V-F (`p3cda.c` deletes all `m` tokens). `sf_p3cda_revocation_broadcast_compression` proves `80 + 2*m < 177*m` (actual `wire.c` `put_rev` payload is `210 B` per token because `authsig.R` is `65 B`, while serialized `Delta_rev` with explicit 2-byte count is `82 + 2*m B`). |
| [`MerklePadReuseAndProtocolSoundness.lean`](VerifiedSFP3CDA/MerklePadReuseAndProtocolSoundness.lean) | Bitvector XOR cancellation `(pad ^ L1) ^ (pad ^ L2) = L1 ^ L2`, independent-mask XOR bijection, single-use boolean slot consumption, DH scalar commutativity, and Schnorr 2-fork linear extraction. | `p3cda_atk4b_*` applies only to manuscript line 310 for `N >= 8` (`p3cda.c` already index-separates masks). `p3cda_atk4c_undefined_t6_mismatch_rejection` assumes `T6 != T4` for an injective map and corresponds only to the line-345 manuscript typo. |

---

## Revision Note (Changes from Initial December 2026 Draft)

1. **Retitled and recalibrated tone**: Replaced sensational phrasing ("complete falsification", "total collapse", "100% break", "undocumented loop") with calm, exact descriptions of each observation's scope.
2. **Withdrew `ATK-1c`**: Removed the `SessionStateReveal` claim completely from active claims, tables, and plots.
3. **Narrowed `ATK-1a/b` and `ATK-4c`**: Reclassified `ATK-1a/b` as an omitted peer-corruption exclusion in the printed freshness clause (line 413) and incomplete Game-`G_4` case split; reclassified `ATK-4c` (`T_6` vs. `T_4`) as a manuscript typo absent from Game `G_6`, `P3CDA.pv`, and `p3cda.c`.
4. **Scoped `ATK-2` and separated manuscript vs. official C code**: Scoped `ATK-2` to joint `(psk_k, sk_j)` compromise (Section VI-C5) while noting that one-sided compromise (Section III-C) preserves ECCDH forward secrecy; explicitly credited `chengqi1223/P3CDA` for already wiping `(r_DA, w)` (`ATK-3a`), deleting all identity-indexed tokens (`ATK-4a`), and index-separating Merkle masks (`ATK-4b`), and corrected the `ATK-4b` threshold from `N >= 4` to `N >= 8` (testing adjacent leaves `0` and `1`).
5. **Fixed harness counters, reference figures, and scope labels**: Removed two unincremented C counters, deleted a non-existent `7.407 ms` baseline figure and two unverifiable background citations, replaced hardcoded wire byte estimates (`542`, `1416`, `306 B`) with exact `wire.c` and serialized counts (`502`, `1680`, `338 B`), updated `plot_sf_p3cda.py` to read directly from `benchmark_results.json`, and clearly labeled the local Ed25519 C11 simulation and simplified Lean 4.31.0 algebraic checks.

---

## Reproducing the Artifacts

- **C11 Simulation & Plot**:
  ```bash
  clang -O3 -std=c11 -Wall -Wextra experiments/sf_p3cda_eval.c -o sf_p3cda_eval
  ./sf_p3cda_eval experiments/benchmark_results.json
  python3 experiments/plot_sf_p3cda.py
  ```
- **Lean 4.31.0 Algebraic Checks**:
  ```bash
  lake build
  lake env lean VerifiedSFP3CDA/Audit/Axioms.lean
  ```
