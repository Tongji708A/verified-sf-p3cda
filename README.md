# Verified SF-P3CDA: Cryptanalysis of P3CDA (arXiv:2607.12288v1 & chengqi1223/P3CDA — CK Theorem 1, PFS, Insider Master-Key/Chameleon & Revocation Breaks), 4-DH eCK Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-sf-p3cda/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sf-p3cda/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/SF-P3CDA-Preliminary-Draft.pdf`](paper/SF-P3CDA-Preliminary-Draft.pdf)), reproducible native C11 256-bit prime-order Ed25519 cryptanalysis and benchmark code ([`experiments/sf_p3cda_eval.c`](experiments/sf_p3cda_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedSFP3CDA/`](VerifiedSFP3CDA)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, reference source code, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *P3CDA: Privacy-Preserving and Provably Secure Cross Domain Authentication Scheme for Internet of Drones* ([arXiv:2607.12288v1](https://arxiv.org/abs/2607.12288) and official repository [`chengqi1223/P3CDA`](https://github.com/chengqi1223/P3CDA)) by Chengqi Hou, Beibei Li, Ziqing Zhu, Yang You, and Licheng Wang—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for operational avionics or UAV deployment without independent security certification.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/SF-P3CDA-Preliminary-Draft.pdf`**](paper/SF-P3CDA-Preliminary-Draft.pdf) — *Forward-Secure and Insider-Resilient Cross-Domain Drone Authentication via Key-Separated Chameleon Hashing and Atomic Revocation* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_sf_p3cda_eval.pdf`](paper/figures/fig_sf_p3cda_eval.pdf).
- **Self-Contained Native C11 `P3CDA` Cryptanalysis & `SF-P3CDA` 256-Bit Ed25519 Subgroup Suite**: [`experiments/sf_p3cda_eval.c`](experiments/sf_p3cda_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedSFP3CDA/`](VerifiedSFP3CDA) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedSFP3CDA/Audit/Axioms.lean`](VerifiedSFP3CDA/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2607.12288v1` (`P3CDA` & `chengqi1223/P3CDA`) & How We Improved Them in `SF-P3CDA`

While jointly auditing the protocol specifications, CK security proof (`Theorem 1`, `Games G_0–G_6`), security claims (`Section VI-C`), and every C11 / ProVerif file in the authors' official repository ([`chengqi1223/P3CDA`](https://github.com/chengqi1223/P3CDA)), we discovered **four polynomial-time security failures** across both the manuscript and the official C11 codebase, and constructed **`SF-P3CDA`** to eliminate all four without bilinear pairings:

1. **`ATK-1` — Complete Falsification of `Theorem 1 (Canetti–Krawczyk Session-Key Security)` Under Both `1` Permitted `Corrupt` Query and CK `SessionStateReveal`**:
   - **Problem in `P3CDA`**: Both the paper (`Section V-E`, lines 343–345) and `p3cda.c` (`lines 531, 552`) derive cross-domain session keys solely from two half-static Diffie–Hellman terms `K_1 = psk_k R_B = r_B PPK_k` and `K_2 = r_A PK_j = sk_j R_A`, omitting any ephemeral-ephemeral ECDHE term `r_A r_B G`. Simultaneously, Theorem 1's `Freshness` definition (`line 413`) permits up to one `Corrupt` query (`#Corrupt ≤ 1`) without excluding partnerless sessions whose intended peer was corrupted. (a) Under **`1` `Corrupt(D_i)` query** (`1 ≤ 1`, `0` `Reveal` queries), an active attacker chooses `r_A*`, sends a valid `σ_2* = psk_k + h_3* r_A*` to uncorrupted `GCS_j`, and computes the exact accepted `SK_ji` in **`1,000/1,000` (`100.0%`)** trials (`and symmetrically `1,000/1,000` under `1` `Corrupt(GCS_j)` query -> `Test(D_i)``). `Game G_4` (`lines 473–475`) erroneously assumed the attacker guesses honest `r_A` or `r_B`, and `P3CDA.pv` never modeled `Corrupt`. (b) Under CK **`SessionStateReveal(r_A, r_B)` with `0` `Corrupt` queries**, `(K_1, K_2) = (r_B PPK_k, r_A PK_j)` is computable directly from public wire keys in **`1,000/1,000` (`100.0%`)** trials.
   - **Improvement in `SF-P3CDA`**: Introduces a **NAXOS-hardened 4-component Diffie–Hellman key schedule** (`K_0 = r_A R_B`, `K_1 = psk_k R_B`, `K_2 = r_A PK_j`, `K_3 = psk_k PK_j` with `r_A = H_nx("A", esk_A, psk_k)` and `r_B = H_nx("B", esk_B, sk_j)`) under standard partner-aware eCK freshness, reducing eCK-fresh impersonation, KCI, and `EphemeralReveal(esk_A, esk_B)` key recovery to **`0/3,000` (`0.0%`)**.

2. **`ATK-2` — `100%` Total Collapse of Forward Secrecy (Refutes Section III-C, Table II, & Section VI-C5 Verbatim in Both Manuscript and `p3cda.c`)**:
   - **Problem in `P3CDA`**: Section VI-C5 (`line 577`) explicitly asserts that an attacker who compromises long-term secrets `{(sk_i, psk_1, ..., psk_N), sk_j}` and passively recorded wire points `(R_A, R_B)` cannot compute historical session keys because ephemeral scalars `(r_A, r_B)` were erased. In reality, `K_1 = psk_k R_B` and `K_2 = sk_j R_A` require **neither `r_A` nor `r_B`**, allowing **`1,000/1,000` (`100.0%`)** retroactive recovery of all past session keys in two scalar multiplications.
   - **Improvement in `SF-P3CDA`**: True ephemeral-ephemeral ECDHE `K_0 = r_A r_B G` inside the 4-DH schedule ensures Gap-CDH two-sided Perfect Forward Secrecy after `(esk_A, esk_B)` erasure (**`0/1,000 = 0.0%`** historical recovery even under joint `(psk_k, sk_j)` compromise).

3. **`ATK-3` — Privileged-Insider TA Master-Key Extraction (`sk_pub = w - h_i r_DA`) & `chengqi1223/P3CDA` `r_root` Key-Cancellation Chameleon Collision (`K* = u G - PK_pub`)**:
   - **Problem in `P3CDA`**: (a) Section V-C (`line 301`) and Section VI-C8 (`line 587`) grant a privileged insider read access to TA registration list tuple `{r_DA, P_i, w}` (alongside `ID_i, h_root`), from which `sk_pub = w - H(ID_i, P_i, h_root) · r_DA mod p` extracts the **global TA master secret key in `1` multiplication and `1` subtraction** (**`1,000/1,000 = 100.0%`**), forging arbitrary `GCS_j` private keys (`1,000/1,000`) and unmasking every drone's real identity `ID_i` (`1,000/1,000`). (b) Although `chengqi1223/P3CDA` (`p3cda.c`, lines 167–168) silently wiped `(r_DA, w)`, `ta_record` still persists `e->rroot` (`r_root`, line 149). Because `ch_recover` (`chameleon.c`, lines 30–35) checks `r G + h · (K + PK_pub) == r_root G`, setting **`K* = u G - PK_pub`** and **`r* = r_root - h* u mod p`** cancels `PK_pub` identically without `sk_pub`, forging arbitrary rogue pseudonym trees and extended lifetimes (`tp* = 2099`) in **`1,000/1,000` (`100.0%`)** trials!
   - **Improvement in `SF-P3CDA`**: Stores **zero secret scalars** in `ta_record` (`r_root = H_prf(sk_pub, ID_i, P_i)` is re-derived statelessly) and separates `K` from `PK_pub` via **`h_root = r G + K + H_ch(h_root, M, K) · PK_pub`**, reducing chameleon collisions to Schnorr EUF-CMA under `PK_pub` (**`0/1,000 = 0.0%` forgery even when `r_root` is explicitly leaked to the attacker!**).

4. **`ATK-4` — Multi-Pseudonym Revocation Evasion (`Up to 93.75% Surviving Malicious Tokens`), Merkle Single-Pad Sibling XOR Linkability, & Undefined `T_6` Verification Bug**:
   - **Problem in `P3CDA`**: (a) In Section V-F (`lines 352–357`), revoking a misbehaving token removes only that single element `z_1` from `Acc_i`; all remaining `m - 1` batch-authorized tokens held by the revoked drone self-update publicly via Step 4 (`w_r' = (z_1 - x_r)^{-1}(w_r - Acc_i')`) and remain **`100%` valid** (`50.0%`, `75.0%`, `87.5%`, and **`93.75%` (`7,500/7,500`)** of sibling tokens survive across `m ∈ {2, 4, 8, 16}`). Meanwhile, `p3cda.c`'s undocumented `m`-step loop `dea_revoke_next` (`line 586`) forces every honest drone holding `8` tokens to execute `8m` modular inversions and `8m` scalar multiplications (`69.34 ms` at `m = 16`). (b) Section V-D (`line 310`) reuses one pad `H_1(S_2, r_s)` across all Merkle siblings, leaking static `L_a* ⊕ L_b* = L_a ⊕ L_b` (`1,000/1,000` sessions linked). (c) Section V-E (`line 345`) checks undefined `T_6 != T_4`, rejecting `500/500` honest handshakes.
   - **Improvement in `SF-P3CDA`**: Replaces bilinear accumulators with **pairing-free Ed25519-Schnorr DEA tokens over random domain slots + `1`-frame atomic delta-bitmap revocation**, invalidating **`100.0%` (`8,000/8,000` at `m = 16`, `0` surviving)** of a revoked drone's tokens in **`0.078 ms` (`128.1×` faster DEA)**, compressing `m = 8` broadcasts **`14.75×` (`1,416 B -> 96 B`)**, requiring **`0.000 ms` (`0` ops)** honest-drone witness updates, and eliminating Merkle XOR correlation (`0/1,000`) via level-separated masks.

---

## What We Accomplished & Native C11 Benchmark Summary

| Security / Performance Metric | Baseline `P3CDA` (`arXiv:2607.12288v1` / C-Repo) | Proposed `SF-P3CDA` |
|---|---:|---:|
| `ATK-1a/b` CK `1`-`Corrupt` `Test` Win (`2 × 1,000`) | `2,000/2,000` (`100.0%` broken) | **`0/2,000` (`0.0%`, eCK + KCI)** |
| `ATK-1c` CK `SessionStateReveal` Key Recovery | `1,000/1,000` (`100.0%` broken) | **`0/1,000` (`0.0%`, NAXOS 4-DH)** |
| `ATK-2` Post-Compromise PFS Break (§VI-C5) | `1,000/1,000` (`100.0%` broken) | **`0/1,000` (`0.0%`, ECDHE `K_0`)** |
| `ATK-3a` Paper Insider `sk_pub` & GCS Forgery | `1,000/1,000` (`100.0%` broken) | **`0/1,000` (`0.0%`, 0-secret DB)** |
| `ATK-3b` C-Repo `r_root` Chameleon Collision | `1,000/1,000` (`100.0%` forged) | **`0/1,000` (`0.0%` even w/ `r_root`)** |
| `ATK-4a` Surviving Sibling Tokens (`m = 16`) | `7,500/7,500` (`93.75%` active) | **`0/8,000` (`0.0%`, atomic delta)** |
| `ATK-4b` Merkle Single-Pad Cross-Session Link | `1,000/1,000` (`100.0%` linked) | **`0/1,000` (`0.0%`, level masks)** |
| `ATK-4c` Printed `h_4` (`T_6` vs `T_4`) Honest Accept | `0/500` (`0.0%`, undefined `T_6`) | **`500/500` (`100.0%` + `500/500` trace)** |
| Bilinear Pairings / Full CDA Handshake Time | `2` pairings / `7.407 ms` (Table IV) | **`0` pairings / `1.075 ms` (`6.89×↑`)** |
| DEA Revocation / Honest Drone `8`-Tok Upd (`m = 16`) | `9.993 ms` / `69.340 ms` | **`0.078 ms` (`128×↑`) / `0.000 ms`** |
| CDA Wire Size / Revocation Broadcast (`m = 8`) | `542 B` / `1,416 B` | **`306 B` (`1.77×↓`) / `96 B` (`14.75×↓`)** |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Falsification of `P3CDA` Theorem 1 (`CK Session-Key Security` under `<= 1 Corrupt` and `SessionStateReveal`) & Section VI-C5 (`100%` Forward Secrecy collapse without `r_A, r_B`), and `SF-P3CDA` 4-DH eCK/PFS soundness | `p3cda_freshness_permits_one_corrupt`, `p3cda_atk1a_drone_corrupt_impersonation`, `p3cda_atk1b_gcs_corrupt_impersonation`, `p3cda_atk1c_ephemeral_reveal_total_break`, `p3cda_atk2_pfs_collapse_without_ephemerals`, `sf_p3cda_4dh_completeness`, `sf_p3cda_ecdhe_k0_bijective_independence` | [`CKFreshnessAndPFSBreak.lean`](VerifiedSFP3CDA/CKFreshnessAndPFSBreak.lean) |
| Falsification of `P3CDA` Section VI-C8 via privileged-insider TA master-key extraction (`sk_pub = w - h_i r_DA`) and `chengqi1223/P3CDA` `r_root` key-cancellation chameleon collision (`K* = u G - PK_pub`), and `SF-P3CDA` key-separated chameleon DL soundness | `p3cda_atk3a_insider_master_key_extraction`, `p3cda_atk3a_universal_gcs_key_forgery`, `p3cda_atk3a_global_identity_unmasking`, `p3cda_atk3b_rroot_key_cancellation_chameleon_forgery`, `sf_p3cda_chameleon_completeness`, `sf_p3cda_blocks_key_cancellation_attack`, `sf_p3cda_chameleon_schnorr_dl_extractor` | [`InsiderMasterKeyAndChameleonBreak.lean`](VerifiedSFP3CDA/InsiderMasterKeyAndChameleonBreak.lean) |
| Falsification of `P3CDA` Section V-F multi-pseudonym revocation via public Step-4 sibling-token witness self-update (`93.75%` batch tokens survive at `m = 16`), and `SF-P3CDA` atomic multi-slot delta-bitmap revocation | `p3cda_acc_witness_correctness`, `p3cda_atk4a_sibling_token_self_update_bypass`, `p3cda_atk4a_surviving_token_count`, `p3cda_code_sequential_revocation_quadratic_witness_work`, `sf_p3cda_atomic_bitmap_revokes_all_m_tokens`, `sf_p3cda_atomic_bitmap_preserves_all_honest_tokens`, `sf_p3cda_revocation_broadcast_compression` | [`RevocationBypassAndBitmapSoundness.lean`](VerifiedSFP3CDA/RevocationBypassAndBitmapSoundness.lean) |
| Falsification of `P3CDA` Section V-D Merkle single-pad XOR linkability & Section V-E undefined `T_6` failure, and `SF-P3CDA` level-separated masking, single-use replay defense, traceability, and Schnorr token soundness | `p3cda_atk4b_merkle_pad_reuse_xor_leak`, `p3cda_atk4b_cross_session_fingerprint_invariance`, `sf_p3cda_index_separated_mask_uniform_bijection`, `p3cda_atk4c_undefined_t6_mismatch_rejection`, `sf_p3cda_single_use_consumed_blocks_replay_and_reuse`, `sf_p3cda_conditional_traceability_exact_recovery`, `sf_p3cda_schnorr_token_special_soundness` | [`MerklePadReuseAndProtocolSoundness.lean`](VerifiedSFP3CDA/MerklePadReuseAndProtocolSoundness.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Why Wiping `(r_DA, w)` in `chengqi1223/P3CDA` Still Left the Chameleon Hash `100%` Forgeable by an Insider Without `sk_pub` ([`InsiderMasterKeyAndChameleonBreak.lean`](VerifiedSFP3CDA/InsiderMasterKeyAndChameleonBreak.lean))**:
   - **Open Problem During Verification**: When comparing the manuscript (`lines 301, 587`) against `p3cda.c` (`lines 149–168`), we noticed the C implementation wiped `(r_DA, w)` to block direct `sk_pub = w - h_i r_DA` extraction, yet kept `e->rroot` (`r_root`) in `ta_record` so `ta_update` could adapt future pseudonym trees. Does hiding `sk_pub` while storing `r_root` protect chameleon binding?
   - **Our Solution**: **No!** Because `P3CDA` multiplied `(K + PK_pub)` by a single challenge scalar `h = H(LR_1, LR_2, TP_i, K)`, any insider reading `r_root` sets `K* = u G - PK_pub` and `r* = r_root - h* u`, canceling `PK_pub` identically (`p3cda_atk3b_rroot_key_cancellation_chameleon_forgery`). In `SF-P3CDA`, we both eliminate `r_root` storage via `r_root = H_prf(sk_pub, ID_i, P_i)` **and** separate coefficients via `h_root = r G + K + e · PK_pub` (`e = H_ch(h_root, M, K)`), proving in `sf_p3cda_blocks_key_cancellation_attack` and `sf_p3cda_chameleon_schnorr_dl_extractor` that any collision extracts `sk_pub` even when `r_root` is public!
2. **Achieving `O(1)`-Frame Multi-Pseudonym Revocation and `O(0)` Honest-Drone Witness Updates Without Sacrificing Cross-GCS Unlinkability ([`RevocationBypassAndBitmapSoundness.lean`](VerifiedSFP3CDA/RevocationBypassAndBitmapSoundness.lean))**:
   - **Open Problem During Verification**: Assigning all `m` tokens of drone `D_i` the same accumulator scalar would enable `O(1)` revocation, **but would trivially link all `m` tokens at every foreign `GCS_j`**! Conversely, distinct accumulator scalars caused either `93.75%` revocation bypass (manuscript) or `O(m · h)` fleet-wide witness-update stalls (`p3cda.c`).
   - **Our Solution**: `DEA_i` assigns each authorized pseudonym an **independent uniform random slot `slot_k ∈ [0, 65535]`** signed via a pairing-free Schnorr token (`unlinkable across distinct pseudonyms of an honest drone`), while privately indexing `ID_i -> [slot_1, ..., slot_m]`. Upon TA tracing, `DEA_i` broadcasts one compact `96 B` (`m = 8`) signed slot list `Δ_rev`, flipping `m` bits in `GCS_j`'s `8 KiB` bitmap (`sf_p3cda_atomic_bitmap_revokes_all_m_tokens`) with **zero witness updates** on honest drones (`sf_p3cda_atomic_bitmap_preserves_all_honest_tokens`).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedSFP3CDA/Audit/Axioms.lean`](VerifiedSFP3CDA/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedSFP3CDA/Audit/Axioms.lean
  ```
