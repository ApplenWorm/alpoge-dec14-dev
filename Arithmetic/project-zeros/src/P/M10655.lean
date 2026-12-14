module
public import P.M23836
public import P.M93241
public import P.M01722
public import P.M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w180445

open w883580 w357961 w357961.w080701

def w040919 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem w851006 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (w040919 a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem w697802 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : w131897 → ZMod ((P : ℕ) ^ m)} (hE : w239044 τ E (w136914 X)) :
    ∃ E' : w131897 → ZMod ((P : ℕ) ^ n), w239044 (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (w136914 X) ∧
      ∀ ω, v040221 (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := w040919 ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := w104564 (m := (P : ℕ) ^ n) hX
  let R : w131897 → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : w131897 → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have w840436 : w369767 (v908891 R U) := w063112.w523873 hH.1 e
  obtain ⟨hR, hU, w837009⟩ := w250976.1 w840436
  have w967498 : ∀ ω, R ω = v040221 (P : ℕ) m (H ω) := fun ω => w851006 _ _ _ hN (H ω)
  have w710455 : w239044 ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (w136914 X) := by
    refine ⟨hR, le_trans (v724198.w344807 (B := fun ω => H ω ≠ w398963 ((P : ℕ) ^ n) (w136914 X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [w967498, hc]
    exact w798970 hmn (w136914 X ω)
  have w120792 := w239044.w652197 hE w710455
  have w277180 : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      v780494 (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), v780494 fun ω => (E ω, c) ∈ A) + v780494 (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : v780494 (fun ω => (E ω, U ω) ∈ A) ≤ v780494 (fun ω => (R ω, U ω) ∈ A) + v780494 (fun ω => E ω ≠ R ω) :=
      v724198.w268309 fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : v780494 (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), v780494 fun ω => (R ω, c) ∈ A :=
      v724198.w841384 hU w837009.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), v780494 (fun ω => (R ω, c) ∈ A) = v780494 (fun ω => (E ω, c) ∈ A) :=
      fun c => (v724198.w445639 hR (fun r => (r, c) ∈ A)).trans
        (v724198.w445639 hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, w641463⟩ := v724198.w642039 (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 w277180
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact w063112.w523873 (w250976.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have w456038 : v780494 (fun ω => e.symm (E ω, D ω) ≠ w398963 ((P : ℕ) ^ n) (w136914 X) ω) ≤
        v780494 (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + v780494 (fun ω => H ω ≠ w398963 ((P : ℕ) ^ n) (w136914 X) ω) :=
      v724198.w268309 fun ω hB hC w713276 => by
        push_neg at hB hC
        apply w713276
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have w475049 : v780494 (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ v780494 (fun ω => E ω ≠ R ω) + v780494 (fun ω => D ω ≠ U ω) :=
      v724198.w268309 fun ω hB hC h => h.elim hB hC
    refine le_trans w456038 ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [w851006] at h
    exact h

end w920300.w180445
