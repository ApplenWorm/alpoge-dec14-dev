import P.M39488
import P.M70776

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w420663
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem w401963 {A : v746865} (d : v622112 A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.w316874 (F.g v)⁻¹ (F.E.fin v)
    rw [F.w501155 v] at e ⊢
    have back : A.tow058570.v481252 (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem w712040 {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') :
    (F.E.w492462 : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem w135568 : w074209 := by
  intro _hV hW w377546 w740268 w572167
  obtain ⟨-, -, -, -, -, -, -, -, -, w499702, -, -, w081872, w245847, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T w112801 hH hT
  obtain ⟨-, w344415, w925635⟩ := w112801
  obtain ⟨w336717, w990903, w111056, w938749⟩ := S.hA.goodReduction F.E
  have w181890 : (F.E.w492462 : ℝ) = k * ρ := w712040 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, w336717 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.v764731 S := by
    intro t
    refine (w111056 t).trans (le_of_eq ?_)
    rw [w181890, w401963 d F, F.w634693]
    unfold w194980.v764731
    ring
  have m1 := w081872 S w336717 (2 * ((k : ℝ) * ρ) * F.v764731 S) S.η w990903 S.w890138 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 w344415) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have w463900 : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have w606045 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul w606045 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have w560602 := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have w066881 := w245847 S s.2 T w344415 (by push_cast; exact hb2)
  have w894543 := w499702 S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => w245847 S (s.1 - N v * s.2) T (sub_ne_zero.2 (w925635 v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨w971503, c1, h1⟩ := m1
  obtain ⟨w643057, c2, h2⟩ := w066881
  obtain ⟨w101995, w915672, h3⟩ := w894543
  refine ⟨w971503 ∪ w643057 ∪ w101995, ?_, ?_⟩
  · have u1 := Finset.card_union_le (w971503 ∪ w643057) w101995
    have w780697 := Finset.card_union_le w971503 w643057
    have hc : ((w971503 ∪ w643057 ∪ w101995).card : ℝ) ≤ w971503.card + w643057.card + w101995.card := by
      have : (w971503 ∪ w643057 ∪ w101995).card ≤ w971503.card + w643057.card + w101995.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at w915672
    calc ((w971503 ∪ w643057 ∪ w101995).card : ℝ) ≤ w971503.card + w643057.card + w101995.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.v764731 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, w347809⟩, w789047⟩ := hB
    have w087246 : w336717 P ≤ S.η := h1 P hP hB1
    obtain ⟨w105579, -⟩ := h2 P hP w347809
    have w358612 := h3 P hP w789047
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => w105579 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (w358612 v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨w747348, w583709⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have w305471 := w353126.w320967 F.E F.w858857 P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((w938749 P E' red).2 s off).trans (by
        rw [w181890]
        exact mul_le_mul_of_nonneg_left w087246 (by positivity))) hinj hP2 hP1
    exact ⟨w105579, hinj, hP1, Real.le_sqrt_of_sq_le w305471⟩

end w439130.E.v902892.w727035.w420663
