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

theorem w297091 {K : Type} [Field K] {M N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) (h)
    (s : Finset L) (u : L → M.F) :
    w322504.w842033 φ h (w381257 s u) = w381257 s fun l => w322504.w842033 φ h (u l) := by
  unfold w381257; induction s.toList <;> simp_all [w322504.w608777, w322504.w127528]

theorem w514110 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (d : v954643 p) :
    B.F γ d = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, hγ⟩).F d) := by
  simp [w052702.F, hγ]

theorem w413587 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (φ : w042895 p) :
    B.H γ φ = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, hγ⟩).H φ) := by
  simp [w052702.H, hγ]

theorem w242266 (B : w052702 p M) (ι : ℕ ↪ ℕ) : ∃ B' : w052702 p M, ∀ γ, w485894 p γ →
    (∀ d, B'.F γ d = B.F γ (w166090 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (w946462 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.v163401 ι, B.B.v163401 B.mass ι, B.φ, B.w553964⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [w514110 _ hγ, w413587 _ hγ, w882689.w854781 B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def w694462 {c : ℝ≥0} (hc : 0 < c) (γ : w354910 (p := p)) : w354910 (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ w645499 p c), (w518993 (p := p) γ.2 hc).smul _⟩

theorem w057178 {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : w354910 (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (w694462 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (w694462 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [w694462, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : w645499 p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have w836948 : 0 ≤ w645499 p c μ := by unfold w645499; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ w836948]
    unfold w645499; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem w711723 {c : ℝ≥0} (hc : 0 < c) (γ γ' : w354910 (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (w645499 p c) =
      n * ∫ μ, ((w694462 hc γ).1 μ * (w694462 hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (w119225 (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [w694462, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem w541476 (B : w052702 p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : w355524 t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : w052702 p M, ∀ γ, w485894 p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • w381257 Finset.univ fun l => B.F (γ ∘ w645499 p c) (w166090 (t l) d)) ∧
      ∀ φ, w736061 p φ →
        B'.H γ φ = c⁻¹ • w381257 Finset.univ fun l => B.H (γ ∘ w645499 p c) (w946462 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := w859952 (p := p) ht Finset.univ
  have := B.B.fin
  let Y : w354910 (p := p) → L → v287062 (B.a.comp δ) := fun γ l =>
    v108763 ht hδ (B.B.w740982 (w694462 hc γ)) l
  have w776505 : ∀ γ γ' l l', (Y γ l).v874542 (Y γ' l') := fun γ γ' l l' =>
    w543528 ht hδ (B.B.v670676 _ _) l l'
  choose Z w483802 w208075 w259312 hZU using fun γ => v378646 B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => w776505 γ γ i j)
  have w079372 : ∀ γ γ' l, (Y γ l).v874542 (Z γ') := fun γ γ' l =>
    ((w259312 γ' (Y γ l) fun j => w776505 γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).v874542 (Z γ') := fun γ γ' => (w259312 γ (Z γ') (w079372 γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (w645499 p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', w187382 B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).w087324 (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).w087324 (Z γ') = (B.B.w740982 (w694462 hc γ)).w087324 (B.B.w740982 (w694462 hc γ')) :=
      fun l => by
      rw [v287062.w087324, w903466.w044525, ← v287062.w087324, (w259312 γ' (Y γ l) fun j => w776505 γ' γ j l).2]
      simp [Y, w345219 ht hδ (B.B.v670676 _ _), v287062.w087324, w903466.w044525]
    rw [(w259312 γ (Z γ') (w079372 γ γ')).2, w711723 hc γ γ' B.B.m]
    simp [hl, B.B.w360990]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (w354910.const 1), w887435 Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, w345219 ht hδ (B.B.v670676 _ _), hij])
        fun i => (B.B.w325923 B.mass _ fun μ hμ => w057178 hc hγ hμ).v163401 B.mass (t i)),
      B.φ, B.w553964⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have w836948 := w518993 hγ hc' <;>
  have w498994 := B.B.smul c⁻¹ ⟨γ ∘ w645499 p c, w836948⟩ (w694462 hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [w514110 _ hγ]; refine (congrArg _ (w483802 ⟨γ, hγ⟩ d)).trans ?_
    simp only [w297091, w024786, w514110 B w836948]
    exact congrArg _ (funext fun l => (congrArg _ (w498994.F (w577917 hd))).trans
      (w322504.w919229 _ _ _ _))
  · rw [w413587 _ hγ]; refine (congrArg _ (w208075 ⟨γ, hγ⟩ φ)).trans ?_
    simp only [w297091, w024786, w413587 B w836948]
    exact congrArg _ (funext fun l => (congrArg _ (w498994.H (hφ.w946462 _))).trans
      (w322504.w919229 _ _ _ _))

end w357961.w080701.w910652
