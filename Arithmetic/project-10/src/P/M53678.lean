module

public import P.M12747
public import P.M11194
public import P.M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w910652
open w903466 v287062
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {L : Type}

theorem w297091 {K : Type} [Field K] {M N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) (h) (s : Finset L) (u : L → M.F) :
    w322504.w842033 φ h (w381257 s u) = w381257 s fun l => w322504.w842033 φ h (u l) := by
  unfold w381257
  induction s.toList with
  | nil => exact w608777 φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, w127528, ih, List.map_cons, List.foldr_cons]

theorem w514110 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (d : v954643 p) :
    B.F γ d = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem w413587 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (φ : w042895 p) :
    B.H γ φ = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem w242266 (B : w052702 p M) (ι : ℕ ↪ ℕ) : ∃ B' : w052702 p M, ∀ γ, w485894 p γ →
    (∀ d, B'.F γ d = B.F γ (w166090 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (w946462 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.v163401 B.mass ι, B.φ, B.w553964⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [w514110 _ hγ, w514110 _ hγ]
    exact congrArg (fun X : v287062 _ => w322504.w842033 B.φ _ (X.F d)) (B.B.w854781 B.mass ι ⟨γ, hγ⟩)
  · rw [w413587 _ hγ, w413587 _ hγ]
    exact congrArg (fun X : v287062 _ => w322504.w842033 B.φ _ (X.H φ)) (B.B.w854781 B.mass ι ⟨γ, hγ⟩)

def w694462 {c : ℝ≥0} (hc : 0 < c) (γ : w354910 (p := p)) : w354910 (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ w645499 p c), (w518993 (p := p) γ.2 hc).smul _⟩

theorem w057178 {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : w354910 (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (w694462 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (w694462 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (w694462 hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (w645499 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : w645499 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (w986770 (NNReal.coe_pos.2 hc) hμ).1), w645499, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem w711723 {c : ℝ≥0} (hc : 0 < c) (γ γ' : w354910 (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (w645499 p c) =
      n * ∫ μ, ((w694462 hc γ).1 μ * (w694462 hc γ').1 μ : ℝ) ∂m := by
  have w766448 : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (w119225 _).aemeasurable w766448.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [w694462, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem w541476 (B : w052702 p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : w355524 t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : w052702 p M, ∀ γ, w485894 p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • w381257 Finset.univ fun l => B.F (γ ∘ w645499 p c) (w166090 (t l) d)) ∧
      ∀ φ, w736061 p φ → B'.H γ φ = c⁻¹ • w381257 Finset.univ fun l => B.H (γ ∘ w645499 p c) (w946462 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := w859952 (p := p) ht Finset.univ
  let Y : w354910 → L → v287062 (B.a.comp δ) := fun γ => v108763 ht hδ (B.B.w740982 (w694462 hc γ))
  have compat : ∀ γ γ' l l', v874542 (Y γ l) (Y γ' l') := fun γ γ' => w543528 ht hδ (B.B.v670676 _ _)
  have prod : ∀ γ γ' l l', w087324 (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((w694462 hc γ).1 μ * (w694462 hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [w345219 ht hδ (B.B.v670676 _ _), B.B.w360990]
  choose Z hF hH hV hU using fun γ => v378646 B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have w755921 : ∀ γ γ' l, v874542 (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := w887435 Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (w645499 p c))
    (by rw [Measure.smul_apply, w187382 B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (w755921 γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.w553964⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [w514110 _ hγ, w024786]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((w297091 _ _ _ _).trans (w660159 fun l _ => ?_))
      exact (w514110 B (w694462 hc ⟨γ, hγ⟩).2 _).symm.trans (B.w306921 (w518993 hγ hc) _ (w577917 hd))
    · rw [w413587 _ hγ, w024786]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((w297091 _ _ _ _).trans (w660159 fun l _ => ?_))
      exact (w413587 B (w694462 hc ⟨γ, hγ⟩).2 _).symm.trans (B.w524043 (w518993 hγ hc) _ (hφ.w946462 _))
  · have one : ∀ l, w087324 (Y γ l) (Z γ') = ∫ μ, ((w694462 hc γ).1 μ * (w694462 hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [w087324, w044525]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (w755921 γ γ')).2, w711723 hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.w325923 B.mass _ fun μ => w057178 hc hγ).v163401 B.mass (t l)

end w357961.w080701.w910652
