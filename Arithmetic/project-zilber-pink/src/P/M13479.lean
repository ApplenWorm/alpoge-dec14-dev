import P.M93332
set_option autoImplicit false
noncomputable section
namespace w056784.H
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval eval X)
open w299695 (w524132 E w731930)
open w228282.w642562 (w740649 w892880 w693447)
open w228282.w642562.w231710
variable {r : ℕ}

def w555943 (B : w599178 r ℤ) (μ : w892880 r) : ℤ := (fun j => if j = μ.1.1 ∨ j = μ.1.2 then (1 : ℤ) else 0) ⬝ᵥ
  B *ᵥ fun j => if j = μ.1.1 ∨ j = μ.1.2 then 1 else 0
theorem w993512 (B : w599178 r ℤ) (μ : w892880 r) : w693447 (B.map Int.cast) μ = w555943 B μ := by
  simp only [w693447, w555943, dotProduct, mulVec, map_apply]
  push_cast
  rfl
theorem w009959 {B : w599178 r ℤ} {R : ℕ} (h : ∀ i j, |B i j| ≤ R) (μ : w892880 r) : |w555943 B μ| ≤ 4 * R := by
  have a0 : ∀ j, 0 ≤ (if j = μ.1.1 ∨ j = μ.1.2 then (1 : ℤ) else 0) := fun j => by split_ifs <;> norm_num
  have a1 : ∑ j, (if j = μ.1.1 ∨ j = μ.1.2 then (1 : ℤ) else 0) ≤ 2 :=
    (Finset.sum_le_sum (g := fun j => (if j = μ.1.1 then (1 : ℤ) else 0) + if j = μ.1.2 then 1 else 0) fun j _ => by
      by_cases h1 : j = μ.1.1 <;> by_cases h2 : j = μ.1.2 <;> simp only [eq_true, eq_false, h1, h2] <;>
        split_ifs <;> simp_all).trans (by simp [Finset.sum_add_distrib])
  have a2 : ∀ (x : Fin r → ℤ) (K : ℤ), 0 ≤ K → (∀ j, |x j| ≤ K) →
      |x ⬝ᵥ fun j => if j = μ.1.1 ∨ j = μ.1.2 then 1 else 0| ≤ K * 2 := fun x K h0 hx => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 h0))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (a0 j)]; exact mul_le_mul_of_nonneg_right (hx j) (a0 j)
  rw [w555943, dotProduct_comm]
  exact (a2 _ (R * 2) (by positivity) fun i => a2 _ _ (by positivity) (h i)).trans_eq (by ring)

theorem w688329 : w165809 := by
  classical
  intro r R 𝔲 s hR hr hS hs
  let q : w892880 r → w599178 r ℚ →ₗ[ℚ] ℚ := fun μ =>
    ⟨⟨fun S => w693447 S μ, fun _ _ => by simp [w693447, add_mulVec]⟩, fun _ _ => by simp [w693447, smul_mulVec]⟩
  have hq : ∀ μ S, q μ S = w693447 S μ := fun _ _ => rfl
  let L := LinearEquiv.ofBijective ((LinearMap.pi fun m : s => q m.1).comp 𝔲.subtype) hs
  have hw : ⊤ ≤ Submodule.span ℚ ((LinearMap.pi fun m : s => q m.1) ''
      {A ∈ 𝔲 | ∃ B : w599178 r ℤ, (∀ i j, |B i j| ≤ R) ∧ B.map (Int.cast : ℤ → ℚ) = A}) := fun x _ => by
    obtain ⟨S, rfl⟩ := hs.2 x
    rw [Submodule.span_image]
    exact ⟨S.1, hS S.2, rfl⟩
  let b := (Module.Basis.ofSpan hw).reindex ((Module.Basis.ofSpan hw).indexEquiv (Pi.basisFun ℚ s))
  have hb : ∀ m, ∃ B : w599178 r ℤ, ∃ h : B.map (Int.cast : ℤ → ℚ) ∈ 𝔲, (∀ i j, |B i j| ≤ R) ∧ b m = L ⟨_, h⟩ := fun m => by
    obtain ⟨_, ⟨a1, B, a2, rfl⟩, a3⟩ := Module.Basis.ofSpan_subset hw ⟨_, (Module.Basis.reindex_apply _ _ m).symm⟩
    exact ⟨B, a1, a2, a3.symm⟩
  clear_value b
  choose B w414011 hB e using hb
  obtain ⟨A, hA⟩ : ∃ A : Matrix s s ℤ, ∀ m m', A m m' = w555943 (B m) m'.1 := ⟨of fun m m' => _, fun _ _ => rfl⟩
  have n0 : A.det ≠ 0 := fun h => by
    have a1 : (A.map (Int.cast : ℤ → ℚ)).row = b := funext fun m => funext fun m' => by
      rw [e]; exact (congrArg Int.cast (hA m m')).trans (w993512 _ _).symm
    have a2 := (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (a1 ▸ b.linearIndependent))
    rw [← Int.cast_det, h, Int.cast_zero] at a2
    exact not_isUnit_zero a2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = (Fintype.card s).factorial * (4 * R) ^ Fintype.card s := ⟨_, rfl⟩
  have w635076 : ∀ Y : Matrix s s ℤ, (∀ i j, |Y i j| ≤ 4 * R) → |Y.det| ≤ K := fun Y h =>
    (det_le (abv := AbsoluteValue.abs) h).trans_eq (by rw [hK, nsmul_eq_mul]; push_cast; rfl)
  have c1 : w299695.Le 1 R (Fintype.card s) := ((w299695.Le.v570375 (j := 0) hr).mul (w299695.Le.v570375 hr)).v558824
    ((Fintype.card_subtype_le _).trans ((Fintype.card_subtype_le _).trans (by simp)))
  have w824431 : w299695.Le 4 R K := hK ▸ c1.v576702.mul (((w299695.Le.v458496 (by norm_num)).mul (w299695.Le.v570375 (j := 0) le_rfl)).pow c1)
  have w353047 : (Fintype.card s + 1) * K ≤ w731930 5 R := ((c1.add w299695.Le.v952775).mono.mul w824431) hR
  obtain ⟨z, hz⟩ : ∃ z : w892880 r → s → ℤ, ∀ μ, z μ = cramer A fun m => w555943 (B m) μ := ⟨_, fun _ => rfl⟩
  have w959505 : ∀ μ m, |z μ m| ≤ K := fun μ m => by
    rw [hz, cramer_apply]
    refine w635076 _ fun i j => ?_
    rw [updateCol_apply]
    split_ifs
    exacts [w009959 (hB _) _, hA i j ▸ w009959 (hB _) _]
  have w498638 := w635076 A fun i j => hA i j ▸ w009959 (hB _) _
  have w236842 : ∀ (x : ℤ) (y : s → ℤ), |x| ≤ K → (∀ m, |y m| ≤ K) → (x - ∑ m, y m).natAbs ≤ w731930 5 R := fun x y h1 h2 => by
    refine le_trans ?_ w353047
    zify
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun m _ => h2 m)
    rw [nsmul_eq_mul, Finset.card_univ] at this
    linarith [abs_sub x (∑ m, y m)]
  have sg : ∀ (i j : w892880 r) (x : ℤ), |x| ≤ K → |(Pi.single i x : w892880 r → ℤ) j| ≤ K := fun i j x h => by
    rw [Pi.single_apply]
    split_ifs
    exacts [h, by simp]
  refine ⟨A.det, fun μ o => o.elim (-(A.det - ∑ m, z μ m)) fun μ' => (Pi.single μ A.det : w892880 r → ℤ) μ' -
    ∑ m : s, (Pi.single m.1 (z μ m) : w892880 r → ℤ) μ', n0, by simpa using w236842 _ 0 w498638 (by simp),
    fun μ => ⟨⟨?_, fun S hS => ?_⟩, ?_, fun μ' h => ?_⟩, fun χ hχ h => ?_⟩
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp
  · have a1 : ((((A.det : ℚ) • q μ - ∑ m : s, (z μ m : ℚ) • q m.1).comp 𝔲.subtype).comp L.symm.toLinearMap) = 0 :=
      b.ext fun m => by
        have := congrArg (Int.cast : ℤ → ℚ) (congrFun (mulVec_cramer A fun m => w555943 (B m) μ) m)
        rw [← hz] at this
        simp only [mulVec, dotProduct, hA, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at this
        simp only [e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.subtype_apply,
          LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hq,
          w993512, LinearMap.zero_apply]
        rw [← this, sub_eq_zero]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have a2 := LinearMap.congr_fun a1 (L ⟨S, hS⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.subtype_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hq,
      LinearMap.zero_apply] at a2
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add, Int.cast_sub, Int.cast_sum,
      sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simpa [Pi.single_apply] using a2
  · rintro (_ | μ')
    · exact (Int.natAbs_neg _).trans_le (w236842 _ _ w498638 (w959505 μ))
    · exact w236842 _ _ (sg _ _ _ w498638) fun m => sg _ _ _ (w959505 μ m)
  · beta_reduce
    rw [Option.elim_some, Finset.sum_eq_zero fun (m : s) _ => Pi.single_eq_of_ne (fun e : μ' = m.1 => h (e ▸ m.2)) _,
      sub_zero, Pi.single_apply]
  · have a1 : ∀ μ, χ (some μ) = 0 := fun μ => by
      by_cases hμ : μ ∈ s
      swap
      · exact h μ hμ
      obtain ⟨S, hS⟩ := hs.2 (Pi.single ⟨μ, hμ⟩ 1)
      have := hχ.2 S.1 S.2
      rw [Fintype.sum_option, Option.elim_none, mul_zero, zero_add, Finset.sum_eq_single μ (fun μ' _ ne => ?_) (by simp),
        Option.elim_some, show w693447 S.1 μ = 1 from (congrFun hS ⟨μ, hμ⟩).trans (Pi.single_eq_same _ _), mul_one] at this
      · exact Int.cast_eq_zero.1 this
      by_cases h' : μ' ∈ s
      · exact mul_eq_zero_of_right _ ((congrFun hS ⟨μ', h'⟩).trans (Pi.single_eq_of_ne (fun e => ne (congrArg Subtype.val e)) _))
      · rw [h μ' h', Int.cast_zero, zero_mul]
    funext o
    rcases o with _ | μ
    · simpa [a1] using hχ.1
    · exact a1 μ

end w056784.H
