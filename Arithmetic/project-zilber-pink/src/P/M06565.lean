module

public import P.M44771
public import P.M21322

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace w357961
namespace w529903
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem w481599 (h₀ : A.v968609 S₀) (hU : A.v968609 U) : A.v968609 (S₀ ⊓ U.v663963 t) :=
  w067405 h₀ (w258868 t hU)
theorem w718514 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.v663963 t).map t = U := by
  rw [w394889, ht, top_inf_eq]
theorem w760739 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.v968609 U)
    {q : ℚ} (hq : 0 < q)
    (hn : w027489 t q) : |d.w592511 S₀ t U - (d.w921249 S₀ t - d.w921249 (w550236 S₀ U) (fromCols t (q • 1)) +
      w322504.w553964 U * Real.log q)| ≤ 3 * w894435 (2 * Fintype.card ι + 1) := by
  classical
  unfold v622112.w592511
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := w550236 S₀ U ⊓ v747052.Sub.v663963 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have w220070 := w481599 (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.v663963 t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [w583701 hc.isUnit, w718514 ht]
  have ker : ∀ x ∈ K.1, v089970 A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [w015096, w744018] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [w015096, w237600, v834731, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ v900321 _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, v860310.2 (by simp [w015096, w744018, e])⟩,
        by simp [w015096]⟩
  have m₁ := w854813 d w220070 (w201508 (w999643 h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using w999214 k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [w015096, v834731, w237600, add_zero]
      exact ⟨hx.1.1, v205885.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => v860310.2 (by
      simp only [w234840, w963817, w015096, v834731, w237600, add_zero, zero_add, w744018]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := w854813 d (w201508 (w999643 h₀ hU) _) w220070 (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using w999214 k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [w668979, v834731, w744018]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, v205885.2 (v860310.2 ?_)⟩
      rw [w015096, w744018, v834731]
      change v089970 A.M.W t x + q • ((-q⁻¹) • v089970 A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => v860310.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have w942729 := d.w372065 w220070 t hc
  rw [w718514 ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at w942729
  have := d.w367085 h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := w075866 (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem w418309 (h₀ : A.v968609 S₀) (hS' : A.v968609 S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : w027489 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ v747052.Sub.v663963 (t' - q • (t * g)) ⊥) :
    d.w921249 S' t' ≤ d.w592511 S₀ t (S'.map t') + w322504.w553964 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * w894435 (Fintype.card ι + Fintype.card ι') := by
  unfold v622112.w592511
  set V : A.M.Sub Unit := S'.map t'
  have w220070 : A.v968609 (S₀ ⊓ V.v663963 t) := w481599 h₀ (w807091 t' hS')
  have e : ∀ b ∈ S'.1, v089970 A.M.W t' b = q • v089970 A.M.W t (v089970 A.M.W g b) := fun b hb => by
    have := v860310.1 (v205885.1 (h₂ hb))
    rwa [w234840, w744018, w963817, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.v663963 t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, v205885.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ v747052.Sub.v663963 (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.v663963 t).map (q • t) := by
    rw [w583701 hq.isUnit, w394889]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • v089970 A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := w854813 d w220070 hS' hg h₁' h₂' h₃
  rw [d.w372065 w220070 t hq, ← w583701 hq.isUnit, ← h₃] at m
  linarith [w075866 (Fintype.card ι + Fintype.card ι')]

theorem w308687 [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.w546686 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 X X') =
      (A.pl ℓ).T.rel (A.w199037 ℓ (X ⊔ X')) (A.w199037 ℓ X ⊔ A.w199037 ℓ X') := by
  have hc : w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [w837720, Matrix.one_apply]
  unfold w546686
  rw [hc, w182493, v747052.Sub.v117787, v747052.Sub.v117787, A.w789482, w182493, v747052.Sub.v117787,
    v747052.Sub.v117787]
private theorem w066821 {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem w960852 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : w373349 s (X ⊓ X') = w373349 s X ⊓ w373349 s X') :
    A.w546686 ℓ s X + A.w546686 ℓ s X' +
        A.w546686 ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (w550236 (w373349 s X) (w373349 s X')) ≤
      A.w546686 ℓ s (X ⊔ X') + A.w546686 ℓ s (X ⊓ X') +
        A.w546686 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 X X') := by
  rw [w308687, w308687]
  unfold w546686
  have hA := A.w536965 ℓ s X
  have hB := A.w536965 ℓ s X'
  have htop : v747052.Sub.map (w837720 ℚ s) (X ⊔ X') = w373349 s X ⊔ w373349 s X' := v747052.Sub.v732127 _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (v146988 s ((A.w199037 ℓ).monotone.le_map_sup X X'))
    (A.w536965 ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.w112482 s (A.w199037 ℓ (X ⊔ X')) (A.w199037 ℓ X ⊔ A.w199037 ℓ X')
  rw [htop] at e₂
  rw [v747052.Sub.v732127 s (A.w199037 ℓ X)] at e₂ e₃
  rw [htop]
  refine w066821 ((A.pl ℓ).T.w680505 hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.w199037 ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show v747052.Sub.map (w837720 ℚ s) (X ⊓ X') = _ from h, w569206]
  exact (A.pl ℓ).T.w895721 _ (le_inf (v146988 s ((A.w199037 ℓ).monotone inf_le_left))
    (v146988 s ((A.w199037 ℓ).monotone inf_le_right)))
include d in
theorem w027310 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.v968609 X)
    (hX' : A.v968609 X') (h : w373349 s (X ⊓ X') = w373349 s X ⊓ w373349 s X') :
    A.v918804 s X + A.v918804 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ (w373349 s X) (w373349 s X') ≤
      A.v918804 s (X ⊔ X') + A.v918804 s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (w999643 (w807091 (w837720 ℚ s) hX) (w807091 (w837720 ℚ s) hX'))
  have n₄ := d.summable s _ (w842092 hX hX')
  have w337845 := d.summable s _ (w067405 hX hX')
  have w294147 := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (w999643 hX hX')
  simp only [w241798]
  unfold v746865.v918804
  refine hasSum_le (fun ℓ => ?_)
    (((w337974 n₁).hasSum.add (w337974 n₂).hasSum).add (w337974 n₃).hasSum)
    (((w337974 n₄).hasSum.add (w337974 w337845).hasSum).add (w337974 w294147).hasSum)
  have r := ENNReal.toReal_mono (by simp [w892656, n₄, w337845, w294147]) (w960852 ℓ s h)
  simp [ENNReal.toReal_add, w892656, n₁, n₂, n₃, n₄, w337845, w294147] at r
  simp only [w868590]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem w597716 (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : w373349 (w394675 t) X = X.map t := by
  have h : (w997575 t : ℚ) ≠ 0 := by exact_mod_cast (w270838 t).ne'
  rw [w373349, w841073, w583701 h.isUnit]
theorem w096691 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.w592511 S₀ t U + d.deg U = d.deg (S₀ ⊓ U.v663963 t) - d.deg (S₀ ⊓ v747052.Sub.v663963 t ⊥) +
      A.v918804 (w394675 t) (S₀ ⊓ U.v663963 t) - w322504.w553964 U * Real.log (w997575 t) := by
  have h : (w997575 t : ℚ) ≠ 0 := by exact_mod_cast (w270838 t).ne'
  have w441061 : v569334 (w394675 t) (S₀ ⊓ U.v663963 t) = S₀ ⊓ v747052.Sub.v663963 t ⊥ := by
    rw [v569334, w841073, w956577 h.isUnit, inf_assoc, ← v584414,
      inf_eq_right.2 bot_le]
  unfold v622112.w592511 v622112.w921249 v622112.w907786
  rw [w441061, w597716, w718514 ht]
  ring
theorem w884396 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.v968609 U) (hU' : A.v968609 U') :
    (d.w592511 S₀ t U + d.deg U) + (d.w592511 S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U' - 4 * Fintype.card ι ≤
      (d.w592511 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.w592511 S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have w943191 := w481599 (t := t) h₀ hU
  have w543101 := w481599 (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').v663963 t = (S₀ ⊓ U.v663963 t) ⊔ (S₀ ⊓ U'.v663963 t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (v698166 _ le_sup_left))
        (inf_le_inf_left _ (v698166 _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, w445233⟩ : u ∈ (S₀.map t).1 := ht ▸ v900321 u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine v205885.2 ?_
      rw [w445233]; exact hu
    · refine v205885.2 ?_
      rw [map_sub, w445233, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').v663963 t = (S₀ ⊓ U.v663963 t) ⊓ (S₀ ⊓ U'.v663963 t) := by
    rw [v584414, inf_inf_distrib_left]
  have iX : ∀ V, w373349 (w394675 t) (S₀ ⊓ V.v663963 t) = V := fun V => by rw [w597716, w718514 ht]
  have tm := w027310 d (w394675 t) w943191 w543101 (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.v281426 w943191 w543101
  have w553964 := congrArg (· * Real.log (w997575 t)) (w322504.w863387 U U')
  simp only [w096691 d ht, hsup, hinf]
  nlinarith
end w529903
end w357961
