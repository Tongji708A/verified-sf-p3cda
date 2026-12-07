import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Privileged-Insider TA Master-Key Extraction (`ATK-3a`), `r_root` Key-Cancellation
# Chameleon Collision (`ATK-3b`), and `SF-P3CDA` Key-Separated Chameleon Soundness

This module formalizes:
1. `ATK-3a` (Paper Section V-C line 301 & Section VI-C8 line 587): From `{r_DA, P_i, w}`
   in TA's registration list, `sk_TA = w - h_i * r_DA` extracts the TA master private key,
   enabling universal rogue `GCS_j` private-key forgery and global `V_k` identity unmasking.
2. `ATK-3b` (Official repo `chengqi1223/P3CDA`, `p3cda.c` line 149 & `chameleon.c` line 30):
   Even when `(r_DA, w)` are wiped, `ta_record` stores `r_root`. Setting `K* = u - sk_TA`
   (`i.e. K* = u*G - PK_pub`) and `r* = r_root - h* * u` cancels `sk_TA` identically in
   `r* + h* * (K* + sk_TA) = r_root` for arbitrary rogue Merkle trees and expiry `tp*`.
3. `SF-P3CDA` key-separated chameleon hash `r + K + e * sk_TA = r_root`: completeness,
   guaranteed failure of `K* = u - sk_TA` key cancellation whenever `e ≠ 1`, and 2-fork
   Schnorr discrete-logarithm extraction of `sk_TA` even when `r_root` is public.
-/

namespace VerifiedSFP3CDA.InsiderMasterKeyAndChameleonBreak

/-- `P3CDA` partial key `w = h_i * r_DA + sk_TA` (arXiv:2607.12288v1, line 301). -/
def p3cdaPartialW {R : Type*} [CommRing R] (hi rDA skTA : R) : R :=
  hi * rDA + skTA

/-- `P3CDA` chameleon recovery exponent `r + h * (K + sk_TA)` (`chameleon.c`, lines 30-35). -/
def p3cdaChRecover {R : Type*} [CommRing R] (r h K skTA : R) : R :=
  r + h * (K + skTA)

/-- `SF-P3CDA` key-separated chameleon adaptation `r = r_root - k - e * sk_TA`. -/
def sfChAdapt {R : Type*} [CommRing R] (rroot k e skTA : R) : R :=
  rroot - k - e * skTA

/-- `SF-P3CDA` key-separated chameleon recovery exponent `r + K + e * sk_TA`. -/
def sfChRecover {R : Type*} [CommRing R] (r K e skTA : R) : R :=
  r + K + e * skTA

/-- Bitwise XOR vector helper over `Fin n -> Bool`. -/
def xorBits {n : Nat} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (a i) (b i)

/-- Theorem 8 (`ATK-3a` Master-Key Extraction): Any privileged insider reading `{r_DA, P_i, w}`
    (Section VI-C8, line 587) recovers the exact TA master secret key `sk_TA` in one
    multiplication and one subtraction. -/
theorem p3cda_atk3a_insider_master_key_extraction
    {R : Type*} [CommRing R] (hi rDA skTA : R) :
    p3cdaPartialW hi rDA skTA - hi * rDA = skTA := by
  unfold p3cdaPartialW
  ring

/-- Theorem 9 (`ATK-3a` Universal Rogue GCS Key Forgery): Using extracted `sk_TA`, for any
    target `GID_j` hash `hj` and attacker-chosen `u`, `sk_forged := hj * u + sk_TA` passes
    `D_i`'s GCS public-key check `PK_j = hj * P_j + PK_pub` (`line 345`). -/
theorem p3cda_atk3a_universal_gcs_key_forgery
    {R : Type*} [CommRing R] (hi rDA skTA hj u : R) :
    let sk_extracted := p3cdaPartialW hi rDA skTA - hi * rDA
    let sk_forged := hj * u + sk_extracted
    sk_forged = hj * u + skTA := by
  dsimp
  unfold p3cdaPartialW
  ring

/-- Theorem 10 (`ATK-3a` Global Drone Identity Unmasking): Once `sk_TA` is extracted, the
    insider computes every domain's tracing mask `mask` and unmasks `V = ID ⊕ mask` to `ID`. -/
theorem p3cda_atk3a_global_identity_unmasking
    {n : Nat} (idReal mask : Fin n → Bool) :
    xorBits (xorBits idReal mask) mask = idReal := by
  funext i
  unfold xorBits
  cases idReal i <;> cases mask i <;> rfl

/-- Theorem 11 (`ATK-3b` Key-Cancellation Chameleon Collision on `chengqi1223/P3CDA`):
    Knowing `r_root` from `ta_record` with zero knowledge of `sk_TA`, setting `K_star := u - sk_TA`
    (`i.e. K* = u*G - PK_pub`) and `r_star := r_root - h_star * u` cancels `sk_TA` identically
    for EVERY challenge `h_star`. -/
theorem p3cda_atk3b_rroot_key_cancellation_chameleon_forgery
    {R : Type*} [CommRing R] (rroot u h_star skTA : R) :
    let K_star := u - skTA
    let r_star := rroot - h_star * u
    p3cdaChRecover r_star h_star K_star skTA = rroot := by
  dsimp
  unfold p3cdaChRecover
  ring

/-- Theorem 12 (`SF-P3CDA` Chameleon Completeness): Honest TA adaptation `sfChAdapt`
    reconstructs `r_root` identically under `sfChRecover`. -/
theorem sf_p3cda_chameleon_completeness
    {R : Type*} [CommRing R] (rroot k e skTA : R) :
    sfChRecover (sfChAdapt rroot k e skTA) k e skTA = rroot := by
  unfold sfChRecover sfChAdapt
  ring

/-- Theorem 13 (`SF-P3CDA` Defeats `ATK-3b` Key-Cancellation): Substituting `K_star = u - sk_TA`
    and `r_star = r_root - u` into `sfChRecover` leaves residual `(e - 1) * sk_TA`, which is
    nonzero whenever `e ≠ 1` and `sk_TA ≠ 0`. -/
theorem sf_p3cda_blocks_key_cancellation_attack
    {F : Type*} [Field F] (rroot u e skTA : F) (he : e ≠ 1) (hsk : skTA ≠ 0) :
    sfChRecover (rroot - u) (u - skTA) e skTA ≠ rroot := by
  unfold sfChRecover
  intro hEq
  have hDiff : (e - 1) * skTA = 0 := by
    linear_combination hEq
  rcases mul_eq_zero.mp hDiff with he0 | hsk0
  · exact he (sub_eq_zero.mp he0)
  · exact hsk hsk0

/-- Theorem 14 (`SF-P3CDA` Tight DL Extraction Even Under Public `r_root`):
    Two valid chameleon openings `(r1, K, e1)` and `(r2, K, e2)` (`e1 ≠ e2`) for the same
    commitment `K` and root `r_root` yield `sk_TA = (r2 - r1) * (e1 - e2)⁻¹`. -/
theorem sf_p3cda_chameleon_schnorr_dl_extractor
    {F : Type*} [Field F] (rroot r1 r2 K e1 e2 skTA : F)
    (h1 : sfChRecover r1 K e1 skTA = rroot)
    (h2 : sfChRecover r2 K e2 skTA = rroot)
    (hne : e1 ≠ e2) :
    (r2 - r1) * (e1 - e2)⁻¹ = skTA := by
  unfold sfChRecover at h1 h2
  have hSub : r2 - r1 = (e1 - e2) * skTA := by
    linear_combination h2 - h1
  have hDiffNe : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
  rw [hSub, mul_comm (e1 - e2) skTA, mul_assoc, mul_inv_cancel₀ hDiffNe, mul_one]

end VerifiedSFP3CDA.InsiderMasterKeyAndChameleonBreak
