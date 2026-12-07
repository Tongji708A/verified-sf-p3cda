import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Merkle Single-Pad Reuse Linkability (`ATK-4b`), Undefined `T_6` Verification Failure (`ATK-4c`),
# and `SF-P3CDA` Unlinkability, Single-Use Replay Defense, Traceability, & Schnorr Soundness

This module formalizes:
1. `ATK-4b` (Paper Section V-D line 310): Reusing the single 256-bit pad `H_1(S_2, r_s)` across
   every sibling node `L_k* = pad ⊕ L_k` in `π*` leaks `L_a* ⊕ L_b* = L_a ⊕ L_b` identically,
   creating a session-invariant static fingerprint across logins.
2. `SF-P3CDA` level-separated Merkle masking `m_a, m_b`: bijective uniform masking of pairwise
   sibling XORs, eliminating static correlation.
3. `ATK-4c` (Paper Section V-E lines 343-345): Timestamp mismatch `T_6 ≠ T_4` causes deterministic
   honest-session verification failure under collision-free `h_4`, fixed by `SF-P3CDA`.
4. `SF-P3CDA` one-time token consumption, conditional TA identity tracing, and 2-special-soundness
   discrete-log extraction for `DEA_i`'s pairing-free Schnorr authorization signatures.
-/

namespace VerifiedSFP3CDA.MerklePadReuseAndProtocolSoundness

/-- Bitstring XOR over `Fin k → Bool`. -/
def bXor {k : Nat} (u v : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (u i) (v i)

/-- `SF-P3CDA` single-use slot consumption state transition: returns `(accepted, nextConsumed)`. -/
def sfConsumeSlot (consumed : Nat → Bool) (slot : Nat) : Bool × (Nat → Bool) :=
  if consumed slot then
    (false, consumed)
  else
    (true, fun s => consumed s || decide (s = slot))

/-- Pairing-free Schnorr response `s = k + e * sk`. -/
def sfSchnorrResp {R : Type*} [CommRing R] (k e sk : R) : R :=
  k + e * sk

/-- Theorem 22 (`ATK-4b` Single-Pad Cancellation): In `P3CDA` line 310, XORing the same pad
    with two Merkle sibling nodes `L1` and `L2` yields `(pad ⊕ L1) ⊕ (pad ⊕ L2) = L1 ⊕ L2`. -/
theorem p3cda_atk4b_merkle_pad_reuse_xor_leak
    {k : Nat} (pad L1 L2 : Fin k → Bool) :
    bXor (bXor pad L1) (bXor pad L2) = bXor L1 L2 := by
  funext i
  unfold bXor
  cases pad i <;> cases L1 i <;> cases L2 i <;> rfl

/-- Theorem 23 (`ATK-4b` Cross-Session Linkability Invariance): Two completely independent
    login sessions using fresh pads `padA` and `padB` emit the exact same pairwise sibling XOR. -/
theorem p3cda_atk4b_cross_session_fingerprint_invariance
    {k : Nat} (padA padB L1 L2 : Fin k → Bool) :
    bXor (bXor padA L1) (bXor padA L2) = bXor (bXor padB L1) (bXor padB L2) := by
  rw [p3cda_atk4b_merkle_pad_reuse_xor_leak, p3cda_atk4b_merkle_pad_reuse_xor_leak]

/-- Theorem 24 (`SF-P3CDA` Index-Separated Mask Bijection): When sibling levels use independent
    masks `m1` and `m2`, for any fixed `(m1, L1, L2)`, the induced pairwise XOR map
    `m2 ↦ (m1 ⊕ L1) ⊕ (m2 ⊕ L2)` is bijective (an involution up to shift), leaking zero static bits. -/
theorem sf_p3cda_index_separated_mask_uniform_bijection
    {k : Nat} (m1 L1 L2 : Fin k → Bool) :
    Function.Bijective (fun m2 : Fin k → Bool => bXor (bXor m1 L1) (bXor m2 L2)) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    funext i
    have hi : xor (xor (m1 i) (L1 i)) (xor (a i) (L2 i)) =
              xor (xor (m1 i) (L1 i)) (xor (b i) (L2 i)) := congrFun h i
    revert hi
    generalize m1 i = x1
    generalize L1 i = x2
    generalize L2 i = x3
    generalize a i = ya
    generalize b i = yb
    cases x1 <;> cases x2 <;> cases x3 <;> cases ya <;> cases yb <;> decide
  · intro y
    refine ⟨bXor (bXor (bXor m1 L1) y) L2, ?_⟩
    funext i
    change xor (xor (m1 i) (L1 i)) (xor (xor (xor (xor (m1 i) (L1 i)) (y i)) (L2 i)) (L2 i)) = y i
    generalize m1 i = x1
    generalize L1 i = x2
    generalize L2 i = x3
    generalize y i = yy
    cases x1 <;> cases x2 <;> cases x3 <;> cases yy <;> rfl

/-- Theorem 25 (`ATK-4c` Undefined `T_6` Mismatch Failure & `SF-P3CDA` Fix):
    For any timestamp-injective authenticator `h4`, checking `T6 ≠ T4` (`P3CDA` line 345) always
    rejects (`h4 T6 ≠ h4 T4`), whereas `SF-P3CDA`'s consistent `T4` check always accepts. -/
theorem p3cda_atk4c_undefined_t6_mismatch_rejection
    {α : Type*} (h4 : Nat → α) (hInj : Function.Injective h4)
    (T4 T6 : Nat) (hNe : T6 ≠ T4) :
    h4 T6 ≠ h4 T4 ∧ h4 T4 = h4 T4 := by
  refine ⟨fun hEq => hNe (hInj hEq), rfl⟩

/-- Theorem 26 (`SF-P3CDA` One-Time Pseudonym Consumption): First presentation of an unconsumed
    token slot succeeds (`= true`), and any second presentation (replay or cross-GCS reuse)
    deterministically fails (`= false`). -/
theorem sf_p3cda_single_use_consumed_blocks_replay_and_reuse
    (consumed : Nat → Bool) (slot : Nat) (hFresh : consumed slot = false) :
    (sfConsumeSlot consumed slot).1 = true ∧
      (sfConsumeSlot (sfConsumeSlot consumed slot).2 slot).1 = false := by
  unfold sfConsumeSlot
  simp [hFresh]

/-- Theorem 27 (`SF-P3CDA` Conditional Traceability via Static TA-DEA Diffie-Hellman):
    `DEA_i` masks `ID_i` under `skDEA * (skTA * g)` and `TA` unmasks under `skTA * (skDEA * g)`,
    recovering `ID_i` identically. -/
theorem sf_p3cda_conditional_traceability_exact_recovery
    {R : Type*} [CommRing R] {k : Nat}
    (maskFn : R → Fin k → Bool) (idReal : Fin k → Bool) (skTA skDEA g : R) :
    let V := bXor idReal (maskFn (skDEA * (skTA * g)))
    bXor V (maskFn (skTA * (skDEA * g))) = idReal := by
  dsimp
  have hDH : skDEA * (skTA * g) = skTA * (skDEA * g) := by ring
  rw [hDH]
  funext i
  unfold bXor
  cases idReal i <;> cases maskFn (skTA * (skDEA * g)) i <;> rfl

/-- Theorem 28 (`SF-P3CDA` Pairing-Free Schnorr Token 2-Special-Soundness):
    Two accepting Schnorr transcripts `(e1, s1)` and `(e2, s2)` (`e1 ≠ e2`) under nonce `k`
    uniquely extract `skDEA = (s1 - s2) * (e1 - e2)⁻¹`. -/
theorem sf_p3cda_schnorr_token_special_soundness
    {F : Type*} [Field F] (k e1 e2 s1 s2 skDEA : F)
    (h1 : s1 = sfSchnorrResp k e1 skDEA)
    (h2 : s2 = sfSchnorrResp k e2 skDEA)
    (hne : e1 ≠ e2) :
    (s1 - s2) * (e1 - e2)⁻¹ = skDEA := by
  unfold sfSchnorrResp at h1 h2
  have hSub : s1 - s2 = (e1 - e2) * skDEA := by
    linear_combination h1 - h2
  have hDiffNe : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
  rw [hSub, mul_comm (e1 - e2) skDEA, mul_assoc, mul_inv_cancel₀ hDiffNe, mul_one]

end VerifiedSFP3CDA.MerklePadReuseAndProtocolSoundness
