module
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w443164
open MvPolynomial Height w439130.V w439130.V.w618655

theorem w921950 {K F γ : Type} [Field K] [Field F] (z : v294081 K F) (y : γ → K) (hy : ∀ k, y k ∈ z.A)
    (P : MvPolynomial γ ℤ) : MvPolynomial.aeval y P ∈ z.A ∧ z.val (MvPolynomial.aeval y P) = MvPolynomial.aeval (z.val ∘ y) P := by
  set w : γ → z.A := fun k => ⟨y k, hy k⟩
  have hsub : (MvPolynomial.aeval w P : K) = MvPolynomial.aeval y P := by
    have := congrArg (fun f => f P) (MvPolynomial.comp_aeval (R := ℤ) (f := w) z.A.subtype.toIntAlgHom)
    simpa [w] using this
  have w107972 : z.val ∘ y = z.φ ∘ w := by
    funext k
    simp [v294081.val, hy k, w]
  refine ⟨hsub ▸ (MvPolynomial.aeval w P).2, ?_⟩
  have hφ := congrArg (fun f => f P) (MvPolynomial.comp_aeval (R := ℤ) (f := w) z.φ.toIntAlgHom)
  simp only [AlgHom.comp_apply, RingHom.toIntAlgHom_apply] at hφ
  rw [w107972, ← hsub]
  refine Eq.trans ?_ hφ
  simp [v294081.val]

private theorem w915963 {q : ℚ} {Z : ℤ} {D : ℕ} (hD : 0 < D) (h : (Z : ℚ) = D * q) :
    max q.num.natAbs q.den ≤ max Z.natAbs D := by
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : q = Rat.divInt Z D := by
    rw [Rat.divInt_eq_div, h]
    field_simp
    push_cast
    ring
  refine max_le_max ?_ ?_
  · rcases eq_or_ne Z 0 with rfl | w512847
    · simp [hq]
    · rw [hq]
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr w512847) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd Z hD'))
  · rw [hq]
    have := Rat.den_dvd Z D
    exact Nat.le_of_dvd hD (by exact_mod_cast this)

theorem w240756 {γ : Type} [Fintype γ] {g : ℕ} {P : MvPolynomial γ ℤ} (hP : v992012 g P) (y : γ → ℚ) :
    logHeight₁ (MvPolynomial.aeval y P) ≤ g * Real.log 2 + 2 * g * ∑ k, logHeight₁ (y k) := by
  set H : γ → ℕ := fun k => max (y k).num.natAbs (y k).den
  have w119855 : ∀ k, 1 ≤ H k := fun k => le_max_of_le_right (y k).den_pos
  set D : ℕ := ∏ k, (y k).den ^ g with w134855
  have hD : 0 < D := Finset.prod_pos fun k _ => pow_pos (y k).den_pos g
  have w795580 : ∀ a ∈ P.support, ∀ k, a k ≤ g := fun a ha k =>
    ((le_degreeOf_of_mem_support k ha).trans (degreeOf_le_totalDegree P k)).trans hP.1
  set Z : ℤ := ∑ a ∈ P.support, P.coeff a * ∏ k, (y k).num ^ a k * ((y k).den : ℤ) ^ (g - a k) with w512847
  have w070465 : (Z : ℚ) = D * MvPolynomial.aeval y P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, w512847]
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [w134855]
    push_cast
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Rat.mul_den_eq_num, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (w795580 a ha k)]
    ring
  have w776354 : Z.natAbs ≤ 2 ^ g * ∏ k, H k ^ g := by
    have w220495 : ∀ a ∈ P.support,
        |∏ k, (y k).num ^ a k * ((y k).den : ℤ) ^ (g - a k)| ≤ ∏ k, (H k : ℤ) ^ g := by
      intro a ha
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
      calc _ ≤ (H k : ℤ) ^ a k * (H k : ℤ) ^ (g - a k) := by
            rw [abs_mul, abs_pow, abs_pow]
            gcongr
            · rw [← Int.natCast_natAbs]
              exact_mod_cast le_max_left _ _
            · rw [Nat.abs_cast]
              exact_mod_cast le_max_right _ _
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (w795580 a ha k)]
    have hsum : (∑ a ∈ P.support, |P.coeff a| : ℤ) ≤ 2 ^ g := by
      have h := hP.2
      have h' : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℤ) ≤ 2 ^ g := by exact_mod_cast h
      simpa [Int.natCast_natAbs] using h'
    have habs : |Z| ≤ 2 ^ g * ∏ k, (H k : ℤ) ^ g := by
      calc |Z| ≤ ∑ a ∈ P.support, |P.coeff a| * ∏ k, (H k : ℤ) ^ g := by
            rw [w512847]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (w220495 a ha) (abs_nonneg _)
        _ = (∑ a ∈ P.support, |P.coeff a|) * ∏ k, (H k : ℤ) ^ g := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Finset.prod_nonneg fun k _ => by positivity)
    have h2 : ((Z.natAbs : ℕ) : ℤ) ≤ ((2 ^ g * ∏ k, H k ^ g : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact habs
    exact_mod_cast h2
  have w348618 : D ≤ 2 ^ g * ∏ k, H k ^ g :=
    calc D ≤ ∏ k, H k ^ g := Finset.prod_le_prod fun k _ => Nat.pow_le_pow_left (le_max_right _ _) g
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hmax := (w915963 hD w070465).trans (max_le w776354 w348618)
  have w152520 : ∀ k, (H k : ℝ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (by have := w119855 k; omega)
  have hpos : (0 : ℝ) < ((max (MvPolynomial.aeval y P).num.natAbs (MvPolynomial.aeval y P).den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (MvPolynomial.aeval y P).den_pos (le_max_right _ _)
  have hS : 0 ≤ ∑ k, logHeight₁ (y k) := Finset.sum_nonneg fun k _ => by positivity
  have hg : (0 : ℝ) ≤ g := by positivity
  rw [Rat.logHeight₁_eq_log_max]
  calc _ ≤ Real.log ((2 ^ g * ∏ k, H k ^ g : ℕ) : ℝ) := Real.log_le_log hpos (by exact_mod_cast hmax)
    _ = g * Real.log 2 + g * ∑ k, logHeight₁ (y k) := by
        push_cast
        rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (w152520 k)),
          Real.log_pow, Real.log_prod (fun k _ => pow_ne_zero _ (w152520 k)), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.log_pow, Rat.logHeight₁_eq_log_max]
    _ ≤ _ := by nlinarith

end w439130.V.w121505.w443164
