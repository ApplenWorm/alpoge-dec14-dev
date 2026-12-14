import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private lemma w575980 (M : Matrix κ κ ℤ)
    (hM : (Int.castRingHom (ZMod 2)).mapMatrix M = 1) {w : κ → ℤ} (hw : M *ᵥ w = 0) : w = 0 := by
  have w557112 : M.det ≠ 0 := by
    intro h0
    have h := RingHom.map_det (Int.castRingHom (ZMod 2)) M
    rw [h0, map_zero, hM, Matrix.det_one] at h
    exact zero_ne_one h
  have h2 : M.det • w = 0 := by
    have h := congrArg (fun x => M.adjugate *ᵥ x) hw
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h
    exact h
  funext i
  have h := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h
  exact h.resolve_left w557112

private lemma w627728 (m : ℕ) (M : Matrix κ κ ℤ) :
    (Int.castRingHom (ZMod m)).mapMatrix M = 1 ↔ ∀ i j, (m : ℤ) ∣ (M - 1) i j := by
  rw [← sub_eq_zero, ← map_one (Int.castRingHom (ZMod m)).mapMatrix, ← map_sub]
  constructor
  · intro h i j
    have h' := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, eq_intCast] at h'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 h'
  · intro h
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 (h i j)

private lemma w657460 (T : Matrix κ κ ℤ) (hT : ∀ i j, (2 : ℤ) ∣ (T - 1) i j)
    {n : ℕ} (hn : Odd n) (v : κ → ℤ) (h : T ^ n *ᵥ v = v) : T *ᵥ v = v := by
  have h1 := (w627728 2 T).2 hT
  have hN : (Int.castRingHom (ZMod 2)).mapMatrix (∑ k ∈ Finset.range n, T ^ k) = 1 := by
    rw [map_sum]
    simp only [map_pow, h1, one_pow]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      ZMod.natCast_eq_one_iff_odd.2 hn, one_smul]
  have hw : (∑ k ∈ Finset.range n, T ^ k) *ᵥ ((T - 1) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, geom_sum_mul, Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]
  have h0 := w575980 _ hN hw
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  exact h0

private lemma w376851 (T : Matrix κ κ ℤ) (hT : ∀ i j, (4 : ℤ) ∣ (T - 1) i j)
    (v : κ → ℤ) (h : T ^ 2 *ᵥ v = v) : T *ᵥ v = v := by
  set B : Matrix κ κ ℤ := Matrix.of fun i j => (1 : Matrix κ κ ℤ) i j + 2 * ((T - 1) i j / 4) with w332491
  have hB : 1 + T = (2 : ℤ) • B := by
    ext i j
    have := Int.mul_ediv_cancel' (hT i j)
    simp only [Matrix.sub_apply] at this
    simp only [w332491, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply,
      smul_eq_mul]
    linarith
  have w347809 : ∀ i j, (2 : ℤ) ∣ (B - 1) i j := by
    intro i j
    simp only [w332491, Matrix.sub_apply, Matrix.of_apply, add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hw : (1 + T) *ᵥ ((T - 1) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, show (1 + T) * (T - 1) = T ^ 2 - 1 by noncomm_ring,
      Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]
  rw [hB, Matrix.smul_mulVec] at hw
  have hw' : B *ᵥ ((T - 1) *ᵥ v) = 0 := by
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (by norm_num)
  have h0 := w575980 B
    ((w627728 2 B).2 w347809) hw'
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  exact h0

theorem w810138.w231670.w771576 : w810138.w817818 := by
  intro κ _ _ T v n hT hn h
  induction n using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hk : 0 < k := by omega
      have w944431 : ∀ i j, (4 : ℤ) ∣ (T ^ 2 - 1 : Matrix κ κ ℤ) i j := by
        have h4 := (w627728 4 T).2 hT
        refine (w627728 4 (T ^ 2)).1 ?_
        rw [map_pow, h4, one_pow]
      have hk' : (T ^ 2) ^ k *ᵥ v = v := by
        rw [← pow_mul, show 2 * k = k + k by ring]
        exact h
      exact w376851 T hT v (ih k (by omega) (T ^ 2) w944431 hk hk')
    · exact w657460 T (fun i j => dvd_trans (by norm_num) (hT i j)) hodd v h
