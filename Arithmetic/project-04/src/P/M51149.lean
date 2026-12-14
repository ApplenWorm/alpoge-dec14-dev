import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w871128

theorem w943755 {F G : ℂ → ℂ} {a : ℤ} (hF : w038964 F a) (hG : w038964 G a) :
    w038964 (F + G) a := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s h1 h2
  calc ‖(F + G) s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ c * ‖s‖ ^ a + d * ‖s‖ ^ a := add_le_add h1 h2
    _ = (c + d) * ‖s‖ ^ a := by ring

theorem w286432 {F : ℂ → ℂ} {a : ℤ} (c : ℂ) (hF : w038964 F a) : w038964 (c • F) a := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨‖c‖ * d, ?_⟩
  filter_upwards [hd] with s h
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem w018936 (a : ℤ) : w038964 0 a := ⟨0, Filter.Eventually.of_forall fun s => by simp⟩

theorem w170517 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
    with s hs
  simpa using hs

theorem w857181 {F : ℂ → ℂ} {a b : ℤ} (hF : w038964 F a) (h : b ≤ a) : w038964 F b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max c 0, ?_⟩
  filter_upwards [hc, w170517, self_mem_nhdsWithin] with s hs hs1 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  calc ‖F s‖ ≤ c * ‖s‖ ^ a := hs
    _ ≤ max c 0 * ‖s‖ ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _)
    _ ≤ max c 0 * ‖s‖ ^ b :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hpos hs1 h) (le_max_right _ _)

theorem w673814 {F G : ℂ → ℂ} {a : ℤ} (hF : w038964 F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = G s) : w038964 G a := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, by filter_upwards [hc, h] with s h1 h2; rwa [← h2]⟩

theorem w276603 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f g : X → ℂ}
    (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 (f + g) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

theorem w498388 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f : X → ℂ} (c : ℂ)
    (hf : U.w750543 f) : U.w750543 (c • f) :=
  fun O σ h => (hf O σ h).const_smul c

theorem w879841 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} : U.w750543 0 :=
  fun _ _ _ => differentiableOn_const 0

def w729691 {X : Type} [TopologicalSpace X] (C : w166840 X 1) {k : ℕ} (β : Fin k → Option ℂ)
    (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (ν : Fin k → ℤ) (m : ℤ) : Submodule ℂ (X → ℂ) where
  carrier := w807118 C β e σ ν m
  add_mem' := fun {f g} hf hg => ⟨w276603 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun i => w943755 (hf.2.2 i) (hg.2.2 i)⟩
  zero_mem' := ⟨w879841, fun _ _ => rfl, fun _ => w018936 _⟩
  smul_mem' := fun c f hf => ⟨w498388 c hf.1, fun x hx => by simp [hf.2.1 x hx],
    fun i => w286432 c (hf.2.2 i)⟩

theorem w070411 {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} {m : ℤ} {f : X → ℂ} :
    f ∈ w729691 C β e σ ν m ↔ f ∈ w807118 C β e σ ν m := Iff.rfl

theorem w525566 {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} : Monotone (w729691 C β e σ ν) := by
  intro m m' h f hf
  refine ⟨hf.1, hf.2.1, fun i => w857181 (hf.2.2 i) ?_⟩
  cases β i with
  | none => simp only [Option.elim]; nlinarith [(Int.natCast_nonneg (e i))]
  | some _ => simp [Option.elim]

section w207321
variable {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem w194139 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) : w940834 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e < r} ∈ 𝓝 (0 : ℂ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_norm.pow e) continuous_const
    · simp [zero_pow he.ne', hr]
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem w351308 (hE : C.w038698 β e σ r) (i : Fin k) : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    s ≠ 0 ∧ σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = w946858 (β i) (e i) s := by
  filter_upwards [w194139 (hE.2.2.1 i).1 hE.1] with s hs
  exact ⟨hs.1, (hE.2.2.1 i).2.2.2 s hs⟩

theorem w159884 {F G : ℂ → ℂ} {a b : ℤ} (hF : w038964 F a) (hG : w038964 G b) :
    w038964 (F * G) (a + b) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c * d, ?_⟩
  filter_upwards [hc, hd, self_mem_nhdsWithin] with s h1 h2 hs
  have hs' : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  rw [Pi.mul_apply, norm_mul, zpow_add₀ hs']
  calc ‖F s‖ * ‖G s‖ ≤ (c * ‖s‖ ^ a) * (d * ‖s‖ ^ b) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = c * d * (‖s‖ ^ a * ‖s‖ ^ b) := by ring

theorem w663044 (n : ℤ) : w038964 (fun s : ℂ => s ^ n) n :=
  ⟨1, Filter.Eventually.of_forall fun s => by simp [norm_zpow]⟩

theorem w934783 (hE : C.w038698 β e σ r) (i : Fin k) :
    w038964 ((fun x => C.p x 0) ∘ σ i) (-(β i).elim (e i : ℤ) fun _ => 0) := by
  cases hb : β i with
  | none =>
    refine w673814 (w663044 (-(e i : ℤ))) ?_
    filter_upwards [w351308 hE i] with s hs
    simp [hs.2.2, w946858, hb, zpow_neg]
  | some b =>
    refine ⟨‖b‖ + 1, ?_⟩
    filter_upwards [w351308 hE i, w170517] with s hs h1
    simp only [Option.elim, neg_zero, zpow_zero, mul_one, Function.comp_apply, hs.2.2, w946858,
      hb]
    calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s‖ ^ e i := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ ‖b‖ + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) h1

theorem w403121 {f : X → ℂ} (hf : C.w750543 f) : C.w750543 ((fun x => C.p x 0) * f) := by
  intro O σ' hs
  refine ((differentiable_apply (0 : Fin 1)).differentiableOn.mul (hf O σ' hs)).congr ?_
  intro ξ hξ
  simp [(hs.2.2 ξ hξ).2]

theorem w207115 (hE : C.w038698 β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ w729691 C β e σ ν m) :
    (fun x => C.p x 0) * f ∈ w729691 C β e σ ν (m + 1) := by
  refine ⟨w403121 hf.1, fun x hx => by simp [hf.2.1 x hx], fun i => ?_⟩
  have h := w159884 (w934783 hE i) (hf.2.2 i)
  cases hb : β i with
  | none =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - (m + 1) * (e i : ℤ) = -(e i : ℤ) + (ν i - m * e i) by ring]
    exact h
  | some b =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - 0 = -0 + (ν i - 0) by ring]
    exact h

theorem w934049 (hE : C.w038698 β e σ r) (i : Fin k) (hb : β i = none) :
    w038964 (fun s => (C.p (σ i s) 0)⁻¹) (e i : ℤ) := by
  refine w673814 (w663044 (e i : ℤ)) ?_
  filter_upwards [w351308 hE i] with s hs
  simp [hs.2.2, w946858, hb]

theorem w252245 (hE : C.w038698 β e σ r) {f : X → ℂ} {m m' : ℤ} (hf : f ∈ w729691 C β e σ ν m')
    (h : (fun x => C.p x 0) * f ∈ w729691 C β e σ ν (m + 1)) : f ∈ w729691 C β e σ ν m := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := w159884 (w934049 hE i hb) (h.2.2 i)
    simp only [hb, Option.elim] at h1 ⊢
    rw [show ν i - m * (e i : ℤ) = (e i : ℤ) + (ν i - (m + 1) * e i) by ring]
    refine w673814 h1 ?_
    filter_upwards [w351308 hE i] with s hs
    have h0 : C.p (σ i s) 0 ≠ 0 := by
      rw [hs.2.2, hb]; simp [w946858, hs.1]
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem w726740 {e₀ : ℕ} {r₀ : ℝ} (he : 0 < e₀) (hr : 0 < r₀) :
    w940834 e₀ r₀ ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e₀ < r₀} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_norm.pow e₀) continuous_const).mem_nhds
      (by simp [zero_pow he.ne', hr])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem w339660 (hE : C.w038698 β e σ r) {G : X → ℂ}
    (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ρ : ℝ, 0 < ρ ∧ ∀ x ∈ C.Ω, (R < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) → ‖G x‖ ≤ ε := by
  obtain ⟨hr, hroots, w234761, hcover⟩ := hE
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, ‖G (σ i s)‖ ≤ ε :=
    Filter.eventually_all.2 fun i => ((hlim i).eventually
      (Metric.closedBall_mem_nhds (0 : ℂ) hε)).mono fun s hs => by simpa using hs
  obtain ⟨δ, hδ, w006139⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 w000881)
  set δ' := min δ 1 with w975505
  have w604623 : 0 < δ' := lt_min hδ one_pos
  have w059560 : δ' ≤ 1 := min_le_right _ _
  set E := ∑ i, e i with w730890
  set q := δ' ^ E with w072005
  have hq : 0 < q := pow_pos w604623 _
  refine ⟨max q⁻¹ r⁻¹, min q r, lt_min hq hr, fun x hx w500537 => ?_⟩
  have w259020 : r⁻¹ < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r := by
    rcases w500537 with h | ⟨b, hb, h⟩
    · exact Or.inl (lt_of_le_of_lt (le_max_right _ _) h)
    · exact Or.inr ⟨b, hb, lt_of_lt_of_le h (min_le_right _ _)⟩
  obtain ⟨⟨i, s⟩, ⟨hs, hsx⟩, -⟩ := hcover x hx w259020
  simp only at hs hsx
  obtain ⟨he, hβ, -, hσ⟩ := w234761 i
  have hps := (hσ s hs).2
  rw [hsx] at hps
  have w533691 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  suffices hsq : ‖s‖ ^ e i < q by
    have hlt : ‖s‖ < δ' := by
      by_contra w112245
      rw [not_lt] at w112245
      have : q ≤ ‖s‖ ^ e i := by
        calc q = δ' ^ E := rfl
          _ ≤ δ' ^ e i := pow_le_pow_of_le_one w604623.le w059560
              (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
          _ ≤ ‖s‖ ^ e i := pow_le_pow_left₀ w604623.le w112245 _
      exact absurd hsq (not_lt.2 this)
    have := w006139 (show dist s 0 < δ by simpa using lt_of_lt_of_le hlt (min_le_left _ _)) hs.1
    rw [← hsx]
    exact this i
  cases w521748 : β i with
  | none =>
    rw [w521748] at hps
    simp only [w946858, Option.elim] at hps
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hps, norm_inv, norm_pow]
    rcases w500537 with h | ⟨b, hb, h⟩
    · have : q⁻¹ < (‖s‖ ^ e i)⁻¹ := lt_of_le_of_lt (le_max_left _ _) (hnorm ▸ h)
      exact (inv_lt_inv₀ hq w533691).1 this
    · exfalso
      have hb' := (hroots b hb).1
      have h1 : ‖C.p x 0‖ ≤ ‖b‖ + ‖C.p x 0 - b‖ := by
        have := norm_add_le b (C.p x 0 - b)
        simpa using this
      have h2 : r⁻¹ < ‖C.p x 0‖ := by
        rw [hnorm]
        exact (inv_lt_inv₀ hr w533691).2 hs.2
      have h3 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
      linarith
  | some b' =>
    rw [w521748] at hps
    simp only [w946858, Option.elim] at hps
    have w458017 := hβ b' w521748
    have hsr : ‖s‖ ^ e i < r := hs.2
    rcases w500537 with h | ⟨b, hb, h⟩
    · exfalso
      have h1 : ‖C.p x 0‖ ≤ ‖b'‖ + ‖s‖ ^ e i := by
        rw [hps, ← norm_pow]
        exact norm_add_le _ _
      have h2 := (hroots b' w458017).1
      have h3 : r⁻¹ ≤ max q⁻¹ r⁻¹ := le_max_right _ _
      linarith
    · by_cases w917417 : b' = b
      · subst w917417
        have : C.p x 0 - b' = s ^ e i := by rw [hps]; ring
        rw [this, norm_pow] at h
        exact lt_of_lt_of_le h (min_le_left _ _)
      · exfalso
        have h1 := (hroots b hb).2 b' w458017 w917417
        have h2 : ‖b' - b‖ ≤ ‖C.p x 0 - b‖ + ‖C.p x 0 - b'‖ := by
          calc ‖b' - b‖ = ‖(C.p x 0 - b) - (C.p x 0 - b')‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h3 : ‖C.p x 0 - b'‖ = ‖s‖ ^ e i := by rw [hps]; simp [norm_pow]
        have h4 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
        linarith

theorem w520776 (L : v602443) (hC : C.w169128) {G : X → ℂ} (hG : C.w750543 G) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ (fun t : ℂ => ∑ᶠ x ∈ C.v288850 (fun _ => t), G x) t := by
  obtain ⟨-, -, w345188, -⟩ := L.w793227 1 X C hC
  have hopen : IsOpen {ξ : v506607 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨τ, hτ, hbij⟩ := w345188 (Metric.ball (fun _ => t) ε) Metric.isOpen_ball
    (convex_ball _ _) (fun ξ hξ => hball hξ)
  have w246726 : Continuous fun t' : ℂ => (fun _ : Fin 1 => t') := continuous_pi fun _ => continuous_id
  have w752278 : ∀ᶠ t' in 𝓝 t, (fun _ : Fin 1 => t') ∈ Metric.ball (fun _ : Fin 1 => t) ε :=
    w246726.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have heq : (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) =ᶠ[𝓝 t]
      fun t' => ∑ᶠ x ∈ C.v288850 (fun _ => t'), G x := by
    filter_upwards [w752278] with t' ht'
    rw [← finsum_mem_eq_of_bijOn (fun j => τ j (fun _ => t')) (hbij _ ht') (fun j _ => rfl),
      finsum_mem_univ, finsum_eq_sum_of_fintype]
  have w196316 : DifferentiableAt ℂ (fun t' : ℂ => (fun _ : Fin 1 => t')) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hsum : DifferentiableAt ℂ (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) t := by
    have h := DifferentiableAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun (j : Fin C.v957260) (t' : ℂ) => G (τ j (fun _ => t'))) (x := t) ?_
    · convert h using 1
      ext t'
      simp [Finset.sum_apply]
    intro j _
    have hd : DifferentiableAt ℂ (G ∘ τ j) (fun _ => t) :=
      (hG _ _ (hτ j)).differentiableAt (Metric.ball_mem_nhds _ hε)
    exact (DifferentiableAt.comp (g := G ∘ τ j) t hd w196316 :
      DifferentiableAt ℂ ((G ∘ τ j) ∘ fun t' : ℂ => (fun _ : Fin 1 => t')) t)
  exact hsum.congr_of_eventuallyEq heq.symm

theorem w505183 (L : v602443) (hC : C.w169128) (hE : C.w038698 β e σ r) {G : X → ℂ}
    (hG : C.w750543 G) (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    ∑ᶠ x ∈ C.v288850 (fun _ => t), G x = 0 := by
  classical
  set w062698 : ℂ → ℂ := fun t => ∑ᶠ x ∈ C.v288850 (fun _ => t), G x with w351038
  set T' : ℂ → ℂ := fun t => if MvPolynomial.eval (fun _ => t) C.Δ = 0 then 0 else w062698 t with hT'
  obtain ⟨-, hcard, -⟩ := L.w793227 1 X C hC
  have w740289 : ∀ ε > 0, ∃ R ρ : ℝ, 0 < ρ ∧ ∀ t, (R < ‖t‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖t - b‖ < ρ) → ‖T' t‖ ≤ C.v957260 * ε := by
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := w339660 hE hlim hε
    refine ⟨R, ρ, hρ, fun t ht => ?_⟩
    simp only [hT']
    split_ifs with h0
    · simp only [norm_zero]; positivity
    · have hfin := hC.2.2.2 (fun _ => t)
      simp only [w351038]
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      calc ‖∑ x ∈ hfin.toFinset, G x‖ ≤ ∑ x ∈ hfin.toFinset, ‖G x‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hfin.toFinset, ε := Finset.sum_le_sum fun x hx => by
            rw [Set.Finite.mem_toFinset] at hx
            have hxp : C.p x = fun _ => t := hx.2
            apply h x hx.1
            simp only [hxp]
            exact ht
        _ = C.v957260 * ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, hcard _ h0]
  have hopen : IsOpen {t : ℂ | MvPolynomial.eval (fun _ => t) C.Δ ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id))
      continuous_const
  have w655727 : ∀ t, MvPolynomial.eval (fun _ => t) C.Δ ≠ 0 → DifferentiableAt ℂ T' t := by
    intro t ht
    refine (w520776 L hC hG t ht).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with t' ht'
    simp [hT', ht', w351038]
  have w762077 : ∀ ε > (0 : ℝ), (C.v957260 : ℝ) * (ε / (C.v957260 + 1)) < ε := by
    intro ε hε
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have w217531 : ∀ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ContinuousAt T' b := by
    intro b hb
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := w740289 (ε / (C.v957260 + 1)) (by positivity)
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    have w055743 : T' b = 0 := by simp [hT', hb]
    rw [w055743, dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inr ⟨b, hb, by rwa [dist_eq_norm] at ht⟩)) (w762077 ε hε)
  have hdiff : Differentiable ℂ T' := by
    intro t
    by_cases ht : MvPolynomial.eval (fun _ => t) C.Δ = 0
    · have hr := hE.1
      have hball : Metric.ball t r ∈ 𝓝 t := Metric.ball_mem_nhds _ hr
      have hon : DifferentiableOn ℂ T' (Metric.ball t r \ {t}) := by
        intro t' ht'
        apply DifferentiableAt.differentiableWithinAt
        apply w655727
        intro h0
        have h1 := (hE.2.1 t ht).2 t' h0 (by simpa using ht'.2)
        have h2 : ‖t' - t‖ < r := by simpa [dist_eq_norm] using ht'.1
        linarith
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1
        ⟨hon, w217531 t ht⟩).differentiableAt hball
    · exact w655727 t ht
  have w013978 : Tendsto T' (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := w740289 (ε / (C.v957260 + 1)) (by positivity)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with t ht
    rw [dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inl ht)) (w762077 ε hε)
  have h0 := hdiff.apply_eq_of_tendsto_cocompact t w013978
  simpa [hT', ht, w351038] using h0

theorem w644896 (P : MvPolynomial (Fin 1) ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℂ, 1 ≤ ‖t‖ →
    ‖MvPolynomial.eval (fun _ => t) P‖ ≤ A * ‖t‖ ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.prod_pow_eq_pow_sum, norm_pow]
  exact pow_le_pow_right₀ ht (MvPolynomial.le_totalDegree hd)

theorem w615692 (P : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ fun ξ : v506607 1 => MvPolynomial.eval ξ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact fun ξ => (hp ξ).add (hq ξ)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact fun ξ => (hp ξ).mul (differentiable_apply n ξ)

theorem w034276 (P : MvPolynomial (Fin 1) ℂ) (b : ℂ)
    (hb : MvPolynomial.eval (fun _ => b) P = 0) :
    ∃ A > 0, ∀ᶠ u in 𝓝 (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + u) P‖ ≤ A * ‖u‖ := by
  have hd : Differentiable ℂ fun u : ℂ => MvPolynomial.eval (fun _ : Fin 1 => b + u) P :=
    (w615692 P).comp
      (differentiable_pi.2 fun _ => (differentiable_const b).add differentiable_id)
  obtain ⟨A, hA, hO⟩ := ((hd 0).hasFDerivAt.isBigO_sub).exists_pos
  refine ⟨A, hA, ?_⟩
  filter_upwards [hO.bound] with u hu
  simpa [hb] using hu

theorem w126777 {F : ℂ → ℂ} {K : ℝ} {a : ℤ} (ha : 1 ≤ a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ K * ‖s‖ ^ a) : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℂ => |K| * ‖s‖) ?_ ?_
  · filter_upwards [h, w170517, self_mem_nhdsWithin] with s hs hs1 hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖F s‖ ≤ K * ‖s‖ ^ a := hs
      _ ≤ |K| * ‖s‖ ^ a := mul_le_mul_of_nonneg_right (le_abs_self K) (zpow_nonneg hpos.le _)
      _ ≤ |K| * ‖s‖ ^ (1 : ℤ) := mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right_of_le_one₀ hpos hs1 ha) (abs_nonneg K)
      _ = |K| * ‖s‖ := by rw [zpow_one]
  · have : Tendsto (fun s : ℂ => |K| * ‖s‖) (𝓝 0) (𝓝 (|K| * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

theorem w819701 (hE : C.w038698 β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ w729691 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (b : ℂ) (w521748 : β i = some b) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i + N) := by
  obtain ⟨hr, -, w234761, -⟩ := hE
  obtain ⟨he, hβ, -, hσ⟩ := w234761 i
  have w580621 := hβ b w521748
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [w521748] at hc₁
  obtain ⟨A, hA, w445462⟩ := w034276 C.Δ b w580621
  have htend : Tendsto (fun s : ℂ => s ^ e i) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e i) (𝓝 0) (𝓝 (0 ^ e i)) := (continuous_pow _).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  set H := 1 + |K| * (1 + (‖b‖ + 1) ^ 2) ^ c with hH
  refine ⟨max c₁ 0 * A ^ N * H, ?_⟩
  filter_upwards [hc₁, htend.eventually w445462, w726740 he hr, w170517,
    self_mem_nhdsWithin] with s hs1 w344415 w874173 w122819 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨w976298, hp⟩ := hσ s w874173
  rw [w521748] at hp
  simp only [w946858, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => b + s ^ e i :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ ν i := by
    simp only [Option.elim, sub_zero, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have w484094 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * ‖s‖ := by
    rw [hpx]
    calc _ ≤ A * ‖s ^ e i‖ := w344415
      _ ≤ A * ‖s‖ := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hpos.le w122819 he.ne') hA.le
  have w513270 : ‖h (σ i s)‖ ≤ H := by
    refine (hh _ w976298).trans ?_
    rw [hp]
    have h1 : ‖b + s ^ e i‖ ≤ ‖b‖ + 1 := by
      calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by rw [norm_pow]; gcongr; exact pow_le_one₀ hpos.le w122819
    have h2 : (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ (1 + (‖b‖ + 1) ^ 2) ^ c := by gcongr
    have h3 : K * (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ |K| * (1 + (‖b‖ + 1) ^ 2) ^ c :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
    linarith
  rw [norm_mul, norm_mul, norm_pow, zpow_add₀ hpos.ne', zpow_natCast]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ ν i) * (A * ‖s‖) ^ N * H := by gcongr
    _ = max c₁ 0 * A ^ N * H * (‖s‖ ^ ν i * ‖s‖ ^ N) := by ring

theorem w636976 (u : ℝ) (hu : 0 < u) (a : ℤ) (e₀ n : ℕ) :
    u ^ a * ((u ^ e₀)⁻¹) ^ n = u ^ (a - e₀ * n) := by
  rw [inv_pow, ← pow_mul, ← zpow_natCast u (e₀ * n), ← zpow_neg, ← zpow_add₀ hu.ne']
  congr 1

theorem w676899 (hE : C.w038698 β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ w729691 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (w521748 : β i = none) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i - m * e i - e i * (C.Δ.totalDegree * N + 2 * c)) := by
  obtain ⟨hr, -, w234761, -⟩ := hE
  obtain ⟨he, -, -, hσ⟩ := w234761 i
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [w521748] at hc₁
  obtain ⟨A, hA, w914168⟩ := w644896 C.Δ
  set D := C.Δ.totalDegree with hD
  refine ⟨max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c), ?_⟩
  filter_upwards [hc₁, w726740 he hr, w170517, self_mem_nhdsWithin]
    with s hs1 w874173 w122819 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨w976298, hp⟩ := hσ s w874173
  rw [w521748] at hp
  simp only [w946858, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => (s ^ e i)⁻¹ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  set w599387 := (‖s‖ ^ e i)⁻¹ with w536135
  have w864878 : ‖(s ^ e i)⁻¹‖ = w599387 := by rw [norm_inv, norm_pow]
  have w767115 : 1 ≤ w599387 := one_le_inv₀ (pow_pos hpos _) |>.2 (pow_le_one₀ hpos.le w122819)
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ (ν i - m * e i) := by
    simp only [Option.elim, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have w484094 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * w599387 ^ D := by
    rw [hpx, ← w864878]
    exact w914168 _ (w864878 ▸ w767115)
  have w513270 : ‖h (σ i s)‖ ≤ (1 + |K| * 2 ^ c) * w599387 ^ (2 * c) := by
    refine (hh _ w976298).trans ?_
    rw [hp, w864878]
    have h1 : (1 + w599387 ^ 2) ^ c ≤ 2 ^ c * w599387 ^ (2 * c) := by
      rw [pow_mul, ← mul_pow]
      gcongr
      nlinarith
    have h2 : 1 ≤ w599387 ^ (2 * c) := one_le_pow₀ w767115
    have h3 : K * (1 + w599387 ^ 2) ^ c ≤ |K| * (2 ^ c * w599387 ^ (2 * c)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg K))
    nlinarith
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ (ν i - m * e i)) * (A * w599387 ^ D) ^ N *
          ((1 + |K| * 2 ^ c) * w599387 ^ (2 * c)) := by gcongr
    _ = max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c) *
          (‖s‖ ^ (ν i - m * e i) * w599387 ^ (D * N + 2 * c)) := by ring
    _ = _ := by
      rw [w536135, w636976 _ hpos]
      push_cast
      ring_nf

theorem w965572 (L : v602443) (S : v692762) (hC : C.w169128) (hE : C.w038698 β e σ r) :
    ∃ m, w729691 C β e σ ν m = ⊥ := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  set D := C.Δ.totalDegree with hD
  set w679800 : ℕ := ∑ i, (ν i).natAbs with w789863
  set N : ℕ := w679800 + 1 with hN
  refine ⟨-((2 * c + D * N + w679800 + 1 : ℕ) : ℤ), ?_⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext x₀
  by_cases hx₀ : x₀ ∈ C.Ω
  swap
  · exact hf.2.1 x₀ hx₀
  obtain ⟨h, ⟨w938110, -, K, hK⟩, h1, h0⟩ := hc x₀ hx₀
  have w382148 : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c := by
    intro x hx
    have := hK x hx
    have hα : Real.exp (((c : ℝ) • C.α) x) = (1 + ‖C.p x 0‖ ^ 2) ^ c := by
      simp only [Pi.smul_apply, smul_eq_mul, w166840.α, w772194.w142498, Fin.sum_univ_one]
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hα] at this
    nlinarith [sq_nonneg (‖h x‖ - 1), norm_nonneg (h x)]
  set G : X → ℂ := fun x => f x * (MvPolynomial.eval (C.p x) C.Δ) ^ N * h x with hG
  have w245098 := L.w998366 1 X C hC
  have w675891 : C.w750543 G := by
    have w706330 : C.w750543 fun x => MvPolynomial.eval (C.p x) C.Δ := (w245098.1 C.Δ).1
    intro O τ hτ
    exact ((hf.1 O τ hτ).mul ((w706330 O τ hτ).pow N)).mul (w938110 O τ hτ)
  have w460455 : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0) := by
    intro i
    have hsle : (ν i).natAbs ≤ w679800 :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hν : -((ν i).natAbs : ℤ) ≤ ν i := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le _
    have w112734 : ((ν i).natAbs : ℤ) ≤ w679800 := by exact_mod_cast hsle
    have he : 1 ≤ (e i : ℤ) := by exact_mod_cast (hE.2.2.1 i).1
    cases w521748 : β i with
    | none =>
      obtain ⟨K', hK'⟩ := w676899 (N := N) hE hf w382148 i w521748
      refine w126777 ?_ hK'
      have w728137 : ((w679800 : ℤ) + 1) ≤ ((w679800 : ℤ) + 1) * e i := by nlinarith
      have : ν i - (-((2 * c + D * N + w679800 + 1 : ℕ) : ℤ)) * e i - e i * (D * N + 2 * c) =
          ν i + ((w679800 : ℤ) + 1) * e i := by push_cast; ring
      rw [this]
      linarith
    | some b =>
      obtain ⟨K', hK'⟩ := w819701 (N := N) hE hf w382148 i b w521748
      refine w126777 ?_ hK'
      linarith
  have w790066 : (fun _ : Fin 1 => C.p x₀ 0) = C.p x₀ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j]
  have w432456 : MvPolynomial.eval (fun _ => C.p x₀ 0) C.Δ ≠ 0 := by
    rw [w790066]; exact hC.2.1 x₀ hx₀
  have w592256 := w505183 L hC hE w675891 w460455 (C.p x₀ 0) w432456
  rw [w790066] at w592256
  have hfin := hC.2.2.2 (C.p x₀)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at w592256
  have hmem : x₀ ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hx₀, rfl⟩
  rw [Finset.sum_eq_single x₀ (fun x hx w713276 => by
    rw [Set.Finite.mem_toFinset] at hx
    simp [hG, h0 x hx w713276]) (fun h => absurd hmem h)] at w592256
  simp only [hG, h1, mul_one] at w592256
  have w713276 : (MvPolynomial.eval (C.p x₀) C.Δ) ^ N ≠ 0 := pow_ne_zero _ (hC.2.1 x₀ hx₀)
  simpa [w713276] using w592256

theorem w807695 {ρ : ℝ} {n : ℕ} (hn : 0 < n) {z : ℂ} (w333658 : z ≠ 0) (hz : ‖z‖ < min 1 ρ) :
    z ∈ w940834 n ρ :=
  ⟨w333658, (pow_le_of_le_one (norm_nonneg _) (hz.le.trans (min_le_left _ _)) hn.ne').trans_lt
    (hz.trans_le (min_le_right _ _))⟩

theorem w885904 (hE : C.w038698 β e σ r) (i : Fin k) :
    sphere (0 : ℂ) (min (1 / 2) (r / 2)) ⊆ w940834 (e i) r := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  intro z hz
  have hz' : ‖z‖ = min (1 / 2) (r / 2) := by simpa using hz
  have hpos : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  refine w807695 he (by rintro rfl; simp at hz'; linarith) ?_
  rw [hz']
  exact lt_min ((min_le_left _ _).trans_lt (by norm_num))
    ((min_le_right _ _).trans_lt (by linarith))

theorem w900422 (L : v602443) (hC : C.w169128) (hE : C.w038698 β e σ r) {f : X → ℂ} (hf : C.w750543 f)
    (i : Fin k) (μ : ℤ) (j : ℕ) :
    ContinuousOn (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z)))
      (sphere 0 (min (1 / 2) (r / 2))) := by
  have hsub := w885904 hE i
  have w713276 : ∀ z ∈ sphere (0 : ℂ) (min (1 / 2) (r / 2)), z ≠ 0 := fun z hz => (hsub hz).1
  have h1 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (sphere 0 (min (1 / 2) (r / 2))) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => by simpa using w713276 z hz)
  have h2 : ContinuousOn (fun z : ℂ => z ^ (-μ)) (sphere 0 (min (1 / 2) (r / 2))) :=
    continuousOn_id.zpow₀ _ (fun z hz => Or.inl (w713276 z hz))
  have h3 : ContinuousOn (f ∘ σ i) (sphere 0 (min (1 / 2) (r / 2))) :=
    ((L.w446309 X C k β e σ r hC hE).1 f i hf).continuousOn.mono hsub
  exact (h1.pow j).smul (h1.smul (h2.mul h3))

theorem w728976 (L : v602443) (hC : C.w169128) (hE : C.w038698 β e σ r) {f : X → ℂ} (hf : C.w750543 f)
    (i : Fin k) (μ : ℤ) (hμ : w038964 (f ∘ σ i) μ)
    (h0 : ∀ j < e i, (∮ z in C(0, min (1 / 2) (r / 2)),
      (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z))) = 0) :
    w038964 (f ∘ σ i) (μ + e i) := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  have w401770 : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  have w887066 : min (1 / 2 : ℝ) (r / 2) < min 1 r :=
    lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt (by linarith))
  have w221876 : 0 < min 1 r := w401770.trans w887066
  have hdiff := (L.w446309 X C k β e σ r hC hE).1 f i hf
  set g : ℂ → ℂ := fun z => z ^ (-μ) * f (σ i z) with hg
  have hsub : ball (0 : ℂ) (min 1 r) \ {0} ⊆ w940834 (e i) r := fun z hz =>
    w807695 he hz.2 (mem_ball_zero_iff.1 hz.1)
  have hgd : DifferentiableOn ℂ g (ball 0 (min 1 r) \ {0}) := by
    intro z hz
    exact ((differentiableAt_zpow.2 (Or.inl hz.2)).differentiableWithinAt).mul
      ((hdiff z (hsub hz)).mono hsub)
  obtain ⟨c, hc⟩ := hμ
  have w700477 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ c := by
    filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖g s‖ = ‖s‖ ^ (-μ) * ‖f (σ i s)‖ := by simp [hg, norm_zpow]
      _ ≤ ‖s‖ ^ (-μ) * (c * ‖s‖ ^ μ) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
      _ = c := by
        rw [zpow_neg, mul_comm c, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hpos.ne'), one_mul]
  obtain ⟨δ, hδ, w016309⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 w700477)
  set δ' := min δ (min 1 r)
  have w472162 : 0 < δ' := lt_min hδ w221876
  have w855606 := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) w472162)
    (hgd.mono (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))))
    ⟨c, by
      rintro _ ⟨z, hz, rfl⟩
      exact w016309 (by
        rw [dist_zero_right]
        exact (mem_ball_zero_iff.1 hz.1).trans_le (min_le_left _ _)) hz.2⟩
  set G := Function.update g 0 (limUnder (𝓝[{(0 : ℂ)}ᶜ] 0) g) with hG
  have w048693 : ∀ z, z ≠ 0 → G z = g z := fun z hz => Function.update_of_ne hz _ _
  have w779249 : DifferentiableOn ℂ G (closedBall 0 (min (1 / 2) (r / 2))) := by
    intro z hz
    have w484762 : z ∈ ball (0 : ℂ) (min 1 r) :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt w887066)
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases w333658 : z = 0
    · subst w333658
      exact w855606.differentiableAt (ball_mem_nhds _ w472162)
    · have hopen : IsOpen (ball (0 : ℂ) (min 1 r) \ {0}) := isOpen_ball.sdiff isClosed_singleton
      have hat := hgd.differentiableAt (hopen.mem_nhds ⟨w484762, w333658⟩)
      refine hat.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds w333658] with y hy
      exact w048693 y hy
  have hps := w779249.hasFPowerSeriesOnBall (R := ⟨min (1 / 2) (r / 2), w401770.le⟩) w401770
  have w639332 : ∀ n < e i, cauchyPowerSeries G 0 (min (1 / 2) (r / 2)) n = 0 := by
    intro n hn
    have hI : (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ n • (z - 0)⁻¹ • G z) = 0 := by
      refine (circleIntegral.integral_congr w401770.le fun z hz => ?_).trans (h0 n hn)
      have w333658 : z ≠ 0 := by
        rintro rfl
        simp at hz
        linarith
      simp only [w048693 z w333658, hg]
    simp only [cauchyPowerSeries, hI, smul_zero]
    ext
    simp
  have w422160 : HasFPowerSeriesAt G (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))) 0 :=
    hps.hasFPowerSeriesAt
  have w998640 : ∀ y, (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))).partialSum (e i) y = 0 := by
    intro y
    simp only [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [w639332 n (Finset.mem_range.1 hn)]
    rfl
  obtain ⟨K, hK⟩ := (w422160.isBigO_sub_partialSum_pow (e i)).bound
  refine ⟨K, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s hs hs0
  have w936455 : s ≠ 0 := hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 w936455
  simp only [w998640, sub_zero, zero_add, norm_pow, norm_norm] at hs
  rw [w048693 s w936455] at hs
  have w596599 : f (σ i s) = s ^ μ * g s := by
    simp only [hg]
    rw [← mul_assoc, ← zpow_add₀ w936455, add_neg_cancel, zpow_zero, one_mul]
  calc ‖(f ∘ σ i) s‖ = ‖s‖ ^ μ * ‖g s‖ := by
        rw [Function.comp_apply, w596599, norm_mul, norm_zpow]
    _ ≤ ‖s‖ ^ μ * (K * ‖s‖ ^ e i) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
    _ = K * ‖s‖ ^ (μ + e i) := by
        rw [zpow_add₀ hpos.ne', zpow_natCast]
        ring

theorem w134276 (L : v602443) (hC : C.w169128) (hE : C.w038698 β e σ r) (m : ℤ) :
    ∃ w779333 : w729691 C β e σ ν (m + 1) →ₗ[ℂ] ((Σ i : {i : Fin k // β i = none}, Fin (e i.1)) → ℂ),
      ∀ f, w779333 f = 0 → (f : X → ℂ) ∈ w729691 C β e σ ν m := by
  have w401770 : (0 : ℝ) ≤ min (1 / 2) (r / 2) := le_min (by norm_num) (by linarith [hE.1])
  let μ : Fin k → ℤ := fun i => ν i - (m + 1) * e i
  have hint : ∀ f : X → ℂ, C.w750543 f → ∀ i j, CircleIntegrable
      (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ i) * f (σ i z))) 0 (min (1 / 2) (r / 2)) :=
    fun f hf i j => (w900422 L hC hE hf i _ j).circleIntegrable w401770
  refine ⟨{ toFun := fun f q => ∮ z in C(0, min (1 / 2) (r / 2)),
              (z - 0)⁻¹ ^ (q.2 : ℕ) • (z - 0)⁻¹ • (z ^ (-μ q.1.1) * (f : X → ℂ) (σ q.1.1 z))
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro f g
    funext q
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, smul_add]
    exact circleIntegral.integral_add (hint _ f.2.1 _ _) (hint _ g.2.1 _ _)
  · intro c f
    funext q
    show _ = c • (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ (q.2 : ℕ) • (z - 0)⁻¹ •
      (z ^ (-μ q.1.1) * (f : X → ℂ) (σ q.1.1 z)))
    rw [← circleIntegral.integral_smul]
    congr 1
    funext z
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · intro f hf
    have hf' : (f : X → ℂ) ∈ w807118 C β e σ ν (m + 1) := f.2
    refine ⟨hf'.1, hf'.2.1, fun i => ?_⟩
    have hfi := hf'.2.2 i
    cases hi : β i with
    | some b => simpa [hi] using hfi
    | none =>
      rw [hi] at hfi
      have := w728976 L hC hE hf'.1 i (μ i) (by simpa using hfi)
        (fun j hj => congrFun hf ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      simp only [Option.elim]
      convert this using 2
      simp only [μ]
      ring

theorem w945978 (L : v602443) (hC : C.w169128) (hE : C.w038698 β e σ r) :
    Fintype.card (Σ i : {i : Fin k // β i = none}, Fin (e i.1)) = C.v957260 := by
  classical
  have h := (L.w446309 X C k β e σ r hC hE).2.2.2.2.2.1 none (fun c hc => by simp at hc)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← h]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem w796167 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ (fun u : ℂ => MvPolynomial.eval (fun _ => b + u) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((differentiable_const b).add differentiable_id)

theorem w877184 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ)
    (hb : MvPolynomial.eval (fun _ => b) Q = 0) (e : ℕ) (he : 0 < e) :
    ∃ A > 0, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s‖ := by
  obtain ⟨A, hA, w088162⟩ := ((w796167 b Q).differentiableAt (x := 0)).isBigO_sub.exists_pos
  have ht : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 (0 ^ e)) := (continuous_pow e).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (w088162.comp_tendsto ht).bound
  refine ⟨A, hA, ?_⟩
  filter_upwards [h2, w170517] with s hs hs1
  simp only [Function.comp, add_zero, hb, sub_zero] at hs
  calc ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s ^ e‖ := hs
    _ ≤ A * ‖s‖ := by
      gcongr
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hs1 he.ne'

theorem w340557 {F : ℂ → ℂ} (hF : MeromorphicAt F 0) : ∃ n : ℕ, w038964 F (-(n : ℤ)) := by
  obtain ⟨n, hn⟩ := hF
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ s in 𝓝 (0 : ℂ), ‖(s - 0) ^ n • F s‖ ≤ B :=
    ⟨_, (hn.continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun s hs => hs.le⟩
  refine ⟨n, B, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with s hs hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  rw [sub_zero, norm_smul, norm_pow] at hs
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos n)]
  linarith [mul_comm (‖s‖ ^ n) ‖F s‖]

theorem w569232 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 e r := by
  have hc : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ e)) :=
    ((continuous_norm.pow e).tendsto 0)
  rw [norm_zero, zero_pow he.ne'] at hc
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds hr)), self_mem_nhdsWithin]
    with s hs hs0
  exact ⟨hs0, hs⟩

theorem w321951 (L : v602443) (S : v692762) (hC : C.w169128) (hE : C.w038698 β e σ r)
    (x₀ : X) (hx₀ : x₀ ∈ C.Ω) : ∃ m g, g ∈ w729691 C β e σ ν m ∧ g x₀ = 1 ∧
      ∀ x ∈ C.v288850 (C.p x₀), x ≠ x₀ → g x = 0 := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  obtain ⟨h, hh, w662807, w867179⟩ := hc x₀ hx₀
  obtain ⟨hQ, w633072, -, -, -, -, hα, -⟩ := L.w998366 1 X C hC
  have w123776 : C.w021741 ((c : ℝ) • C.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  have w146983 : C.w418478 h := ((L.w329465 1 X C hC).2 _ w123776).2.2.1 h (Or.inr hh)
  set D : X → ℂ := fun x => MvPolynomial.eval (C.p x) C.Δ with hD
  set N : ℕ := ∑ i, (ν i).toNat with hN
  have w262353 : ∀ i, ν i ≤ N := by
    intro i
    refine (Int.self_le_toNat _).trans ?_
    rw [hN]
    push_cast
    exact Finset.single_le_sum (f := fun i => ((ν i).toNat : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  set F : X → ℂ := fun x => D x ^ N * h x with hF
  have w331663 : C.w418478 F := by
    have h2 := (w633072 _ _ (hQ (C.Δ ^ N)) w146983).2
    convert h2 using 1
    ext x
    simp [F, D, map_pow]
  have hD0 : D x₀ ≠ 0 := hC.2.1 x₀ hx₀
  have w234761 := L.w446309 X C k β e σ r hC hE
  have w024335 : ∀ i, MeromorphicAt (F ∘ σ i) 0 := (w234761.2.1 F w331663.1).1 w331663
  choose n hn using fun i => w340557 (w024335 i)
  refine ⟨∑ i, (((ν i).toNat + n i : ℕ) : ℤ), (D x₀ ^ N)⁻¹ • F,
    ⟨w498388 _ w331663.1, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp [F, hh.2.1 x hx]
  · intro i
    show w038964 ((D x₀ ^ N)⁻¹ • (F ∘ σ i)) _
    refine w286432 _ ?_
    obtain ⟨he, hβ, -, hσ⟩ := hE.2.2.1 i
    cases hb : β i with
    | none =>
      simp only [Option.elim]
      refine w857181 (hn i) ?_
      set M : ℤ := ∑ j, (((ν j).toNat + n j : ℕ) : ℤ) with w357003
      have hm : (((ν i).toNat + n i : ℕ) : ℤ) ≤ M :=
        Finset.single_le_sum (f := fun j => (((ν j).toNat + n j : ℕ) : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hm0 : (0 : ℤ) ≤ M := Finset.sum_nonneg fun _ _ => by positivity
      have he1 : (1 : ℤ) ≤ e i := by exact_mod_cast he
      have hν := Int.self_le_toNat (ν i)
      have hcast : (((ν i).toNat + n i : ℕ) : ℤ) = ((ν i).toNat : ℤ) + (n i : ℤ) := by
        push_cast; ring
      have w728137 := mul_le_mul_of_nonneg_left he1 hm0
      linarith
    | some b =>
      simp only [Option.elim, sub_zero]
      refine w857181 ?_ (w262353 i)
      have w580621 : MvPolynomial.eval (fun _ => b) C.Δ = 0 := hβ b hb
      obtain ⟨A, hA, w914168⟩ := w877184 b C.Δ w580621 (e i) he
      obtain ⟨K, hK⟩ := hh.2.2
      set B : ℝ := max K 0 * Real.exp (c * Real.log (1 + (‖b‖ + 1) ^ 2)) with hB
      refine ⟨A ^ N * (1 + B), ?_⟩
      filter_upwards [w914168, w569232 he hE.1, w170517] with s hs1 w344415 w874173
      obtain ⟨w976298, hp⟩ := hσ s w344415
      rw [hb] at hp
      have hp' : C.p (σ i s) = fun _ => b + s ^ e i := by
        funext j
        rw [Subsingleton.elim j 0, hp]
        rfl
      have hDs : D (σ i s) = MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ := by
        simp only [D, hp']
      have hnorm : ‖C.p (σ i s) 0‖ ≤ ‖b‖ + 1 := by
        rw [hp']
        calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
          _ ≤ ‖b‖ + 1 := by
            gcongr
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) w874173
      have w192066 : C.α (σ i s) ≤ Real.log (1 + (‖b‖ + 1) ^ 2) := by
        simp only [w166840.α, w772194.w142498, Fin.sum_univ_one]
        apply Real.log_le_log (by positivity)
        gcongr
      have w004599 : ‖h (σ i s)‖ ^ 2 ≤ B := by
        refine (hK _ w976298).trans ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        calc K * Real.exp (c * C.α (σ i s)) ≤ max K 0 * Real.exp (c * C.α (σ i s)) := by
              gcongr; exact le_max_left _ _
          _ ≤ B := by
              rw [hB]
              gcongr
      have w420040 : ‖h (σ i s)‖ ≤ 1 + B := by
        nlinarith [norm_nonneg (h (σ i s)), sq_nonneg (‖h (σ i s)‖ - 1)]
      simp only [Function.comp, F, norm_mul, norm_pow, zpow_natCast]
      rw [hDs]
      calc ‖MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ‖ ^ N * ‖h (σ i s)‖
          ≤ (A * ‖s‖) ^ N * (1 + B) := by
            gcongr
          _ = A ^ N * (1 + B) * ‖s‖ ^ N := by ring
  · simp [F, w662807, hD0]
  · intro x hx w713276
    simp [F, w867179 x hx w713276]

theorem w379833 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    w940834 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := by
    have h0 : ‖(0 : ℂ)‖ ^ e < r := by simpa [zero_pow he.ne'] using hr
    exact (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem w295561 {F G : ℂ → ℂ} {a b : ℤ} (K : ℝ) (hF : w038964 F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a)) : w038964 G b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max K 0 * c, ?_⟩
  filter_upwards [hc, h, self_mem_nhdsWithin] with s h1 h2 h3
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 h3
  have hz : 0 ≤ ‖s‖ ^ (b - a) := zpow_nonneg hpos.le _
  calc ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a) := h2
    _ ≤ max K 0 * ‖F s‖ * ‖s‖ ^ (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _)) hz
    _ ≤ max K 0 * (c * ‖s‖ ^ a) * ‖s‖ ^ (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) hz
    _ = max K 0 * c * (‖s‖ ^ a * ‖s‖ ^ (b - a)) := by ring
    _ = max K 0 * c * ‖s‖ ^ b := by rw [← zpow_add₀ hpos.ne']; congr 2; ring

theorem w174884 (hC : C.w169128) (hE : C.w038698 β e σ r) {z : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) {f : X → ℂ} {m : ℤ} (hf : f ∈ w729691 C β e σ ν m)
    (h : ∀ i, β i = some z → w038964 (f ∘ σ i) (ν i + e i)) :
    ∃ g ∈ w729691 C β e σ ν m, ∀ x, f x = (C.p x 0 - z) * g x := by
  have w713276 : ∀ x ∈ C.Ω, C.p x 0 - z ≠ 0 := by
    intro x hx h0
    apply hC.2.1 x hx
    have : C.p x = fun _ => z := by
      funext j; rw [Subsingleton.elim j 0]; exact sub_eq_zero.1 h0
    rw [this]; exact hz
  refine ⟨fun x => f x / (C.p x 0 - z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O τ hτ
    have h0 : Differentiable ℂ (fun ξ : v506607 1 => ξ 0) := by
      have := differentiable_pi.1 (differentiable_id (𝕜 := ℂ) (E := v506607 1)) 0
      simpa using this
    have w745081 : DifferentiableOn ℂ (fun ξ : v506607 1 => ξ 0 - z) O :=
      (h0.sub_const z).differentiableOn
    have hd : DifferentiableOn ℂ (fun ξ : v506607 1 => f (τ ξ) * (ξ 0 - z)⁻¹) O := by
      refine (hf.1 O τ hτ).mul (w745081.inv ?_)
      intro ξ hξ
      obtain ⟨h1, h2⟩ := hτ.2.2 ξ hξ
      have := w713276 _ h1
      rwa [h2] at this
    refine hd.congr fun ξ hξ => ?_
    obtain ⟨-, h2⟩ := hτ.2.2 ξ hξ
    simp only [Function.comp, h2, div_eq_mul_inv]
  · intro x hx; simp [hf.2.1 x hx]
  · intro i
    obtain ⟨he, -, -, hσ⟩ := hE.2.2.1 i
    have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = w946858 (β i) (e i) s :=
      Filter.mem_of_superset (w379833 he hE.1) fun s hs => hσ s hs
    have hfi := hf.2.2 i
    cases hb : β i with
    | none =>
      rw [hb] at hfi w000881
      simp only [Option.elim] at hfi ⊢
      have hδ : (0 : ℝ) < 1 / (‖z‖ + 1) := by positivity
      refine w295561 1 hfi ?_
      filter_upwards [w000881, w170517, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
      simp only [sub_self, zpow_zero, mul_one, one_mul, Function.comp, h1.2, w946858,
        Option.elim]
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
      have w110434 : ‖s‖ < 1 / (‖z‖ + 1) := by simpa using h4
      have hle : ‖s‖ ^ e i ≤ 1 / (‖z‖ + 1) :=
        (pow_le_of_le_one hs0.le h2 he.ne').trans w110434.le
      have hinv := one_div_le_one_div_of_le (pow_pos hs0 (e i)) hle
      simp only [one_div, inv_inv] at hinv
      have hden : 1 ≤ ‖(s ^ e i)⁻¹ - z‖ := by
        have := norm_sub_norm_le (s ^ e i)⁻¹ z
        rw [norm_inv, norm_pow] at this
        linarith
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hden
    | some b =>
      rw [hb] at hfi w000881
      simp only [Option.elim, sub_zero] at hfi ⊢
      by_cases hbz : b = z
      · subst hbz
        refine w295561 1 (h i hb) ?_
        filter_upwards [w000881, self_mem_nhdsWithin] with s h1 h3
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have hq : ν i - (ν i + (e i : ℤ)) = -(e i : ℤ) := by ring
        simp only [Function.comp, h1.2, w946858, Option.elim, add_sub_cancel_left, hq,
          zpow_neg, zpow_natCast, norm_div, norm_pow, one_mul]
        rw [div_eq_mul_inv]
      · have w976236 : 0 < ‖b - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hbz)
        have hδ : (0 : ℝ) < ‖b - z‖ / 2 := by positivity
        refine w295561 (2 / ‖b - z‖) hfi ?_
        filter_upwards [w000881, w170517, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
        simp only [sub_self, zpow_zero, mul_one, Function.comp, h1.2, w946858, Option.elim]
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have w110434 : ‖s‖ < ‖b - z‖ / 2 := by simpa using h4
        have hle : ‖s ^ e i‖ ≤ ‖s‖ := by
          rw [norm_pow]; exact pow_le_of_le_one hs0.le h2 he.ne'
        have hden : ‖b - z‖ / 2 ≤ ‖b + s ^ e i - z‖ := by
          have := norm_sub_norm_le (b - z) (-(s ^ e i))
          rw [norm_neg, sub_neg_eq_add] at this
          have heq : b - z + s ^ e i = b + s ^ e i - z := by ring
          rw [heq] at this
          linarith
        rw [norm_div, div_le_iff₀ (hδ.trans_le hden)]
        calc ‖f (σ i s)‖ = 2 / ‖b - z‖ * ‖f (σ i s)‖ * (‖b - z‖ / 2) := by
              field_simp
          _ ≤ 2 / ‖b - z‖ * ‖f (σ i s)‖ * ‖b + s ^ e i - z‖ := by gcongr
  · intro x
    by_cases hx : x ∈ C.Ω
    · simp only
      rw [mul_div_cancel₀ _ (w713276 x hx)]
    · simp [hf.2.1 x hx]

theorem w280139 (hE : C.w038698 β e σ r) {f : X → ℂ} {W : ℤ} (hf : f ∈ w729691 C β e σ ν W)
    (h : ∀ i, β i = none → w038964 (fun s => s ^ (W * e i) * f (σ i s)) (ν i + e i)) :
    f ∈ w729691 C β e σ ν (W - 1) := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := w159884 (w663044 (-(W * e i))) (h i hb)
    simp only [Option.elim]
    rw [show ν i - (W - 1) * (e i : ℤ) = -(W * e i) + (ν i + e i) by ring]
    refine w673814 h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Pi.mul_apply, Function.comp_apply, zpow_neg]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hs), one_mul]
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem w570060 (hE : C.w038698 β e σ r) {w219224 : ℕ} (c : Fin w219224 → ℂ) (b : Fin w219224 → X → ℂ)
    (w : Fin w219224 → ℤ) (W : ℤ) (hW : ∀ a, c a ≠ 0 → w a ≤ W) (i : Fin k) (hi : β i = none) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) s =
      s ^ (W * e i) * (∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * b a)) (σ i s) := by
  filter_upwards [w351308 hE i] with s hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, hs.2.2,
    hi, w946858, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hca : c a = 0
  · simp [hca]
  have hj : (((W - w a).toNat : ℕ) : ℤ) = W - w a := Int.toNat_of_nonneg (sub_nonneg.2 (hW a hca))
  have key : s ^ (W * (e i : ℤ)) * ((s ^ e i)⁻¹) ^ (W - w a).toNat = s ^ (w a * (e i : ℤ)) := by
    rw [inv_pow, ← pow_mul, ← zpow_natCast s (e i * (W - w a).toNat), ← zpow_neg,
      ← zpow_add₀ hs.1]
    congr 1
    push_cast
    rw [hj]
    ring
  rw [← key]
  ring

theorem w330767 (hC : C.w169128) : ∃ ξ : v506607 1, MvPolynomial.eval ξ C.Δ ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hC.1 (MvPolynomial.funext fun x => by simp [h x])

def w212937 (C : w166840 X 1) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X)
    (ν : Fin k → ℤ) : Submodule ℂ (X → ℂ) := ⨆ m : ℤ, w729691 C β e σ ν m

theorem w048422 {f : X → ℂ} : f ∈ w212937 C β e σ ν ↔ ∃ m, f ∈ w729691 C β e σ ν m :=
  Submodule.mem_iSup_of_directed _ w525566.directed_le

theorem w460200 (m : ℤ) : w729691 C β e σ ν m ≤ w212937 C β e σ ν := le_iSup (w729691 C β e σ ν) m

def Top (hE : C.w038698 β e σ r) : Module.End ℂ (w212937 C β e σ ν) where
  toFun f := ⟨(fun x => C.p x 0) * (f : X → ℂ), by
    obtain ⟨m, hm⟩ := w048422.1 f.2
    exact w048422.2 ⟨m + 1, w207115 hE hm⟩⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring

theorem w766751 (hE : C.w038698 β e σ r) (n : ℕ) (f : w212937 C β e σ ν) :
    (((Top hE ^ n) f : w212937 C β e σ ν) : X → ℂ) = (fun x => C.p x 0 ^ n) * (f : X → ℂ) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    ext x
    have h1 := congrFun ih x
    simp only [Pi.mul_apply] at h1
    change C.p x 0 * _ = _
    rw [h1]; simp only [Pi.mul_apply]; ring

theorem w109156 (hE : C.w038698 β e σ r) (P : Polynomial ℂ) (f : w212937 C β e σ ν) :
    ((Polynomial.aeval (Top hE) P f : w212937 C β e σ ν) : X → ℂ) =
      (fun x => P.eval (C.p x 0)) * (f : X → ℂ) := by
  ext x
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, Pi.mul_apply, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, w766751, Pi.mul_apply, smul_eq_mul]
  ring

end w207321

section w851393
variable {M : Type} [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M) {w219224 : ℕ} (b : Fin w219224 → M)
  (w : Fin w219224 → ℤ)

theorem w306524 (hli : LinearIndependent ℂ (fun z : Fin w219224 × ℕ => (T ^ z.2) (b z.1)))
    (Q : Fin w219224 → Polynomial ℂ) (h : ∑ a, Polynomial.aeval T (Q a) (b a) = 0) : ∀ a, Q a = 0 := by
  classical
  set N := Finset.univ.sup (fun a => (Q a).natDegree) + 1 with hN
  have w795580 : ∀ a, (Q a).natDegree < N := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (Q a).natDegree) (Finset.mem_univ a))
  have w354342 : ∀ a, Polynomial.aeval T (Q a) (b a) =
      ∑ j ∈ Finset.range N, (Q a).coeff j • (T ^ j) (b a) := by
    intro a
    rw [Polynomial.aeval_eq_sum_range' (w795580 a), LinearMap.sum_apply]
    rfl
  have h' : ∑ z ∈ Finset.univ ×ˢ Finset.range N,
      (Q z.1).coeff z.2 • (T ^ z.2) (b z.1) = 0 := by
    rw [Finset.sum_product, ← h]
    exact Finset.sum_congr rfl fun a _ => (w354342 a).symm
  have hz := linearIndependent_iff'.1 hli _ (fun z => (Q z.1).coeff z.2) h'
  intro a
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < N
  · exact hz (a, j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (w795580 a) (not_lt.1 hj))

theorem w042636 (F : ℤ → Submodule ℂ M)
    (w477261 : ∀ m, F m = Submodule.span ℂ
      {f | ∃ (i : Fin w219224) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)})
    (m : ℤ) (g : M) (hg : g ∈ F m) : ∃ P : Fin w219224 → Polynomial ℂ,
      g = ∑ a, Polynomial.aeval T (P a) (b a) ∧ ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  classical
  rw [w477261 m] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    refine ⟨Pi.single i (Polynomial.X ^ j), ?_, ?_⟩
    · rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    · intro a j' hj'
      by_cases ha : a = i
      · subst ha
        simp only [Pi.single_eq_same, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff]
        rintro rfl
        omega
      · simp [ha]
  | zero => exact ⟨0, by simp, fun _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hP'⟩ := hx
    obtain ⟨P', hQ, hQ'⟩ := hy
    refine ⟨P + P', ?_, fun a j hj => ?_⟩
    · rw [hP, hQ, ← Finset.sum_add_distrib]
      simp [map_add, LinearMap.add_apply]
    · simp [hP' a j hj, hQ' a j hj]
  | smul c x _ hx =>
    obtain ⟨P, hP, hP'⟩ := hx
    refine ⟨c • P, ?_, fun a j hj => ?_⟩
    · rw [hP, Finset.smul_sum]
      simp [map_smul, LinearMap.smul_apply]
    · simp [hP' a j hj]

theorem w599252 (hli : LinearIndependent ℂ (fun z : Fin w219224 × ℕ => (T ^ z.2) (b z.1)))
    (m : ℤ) (hm : ∀ a, w a ≤ m + 1) :
    (Module.finrank ℂ (Submodule.span ℂ
      {f | ∃ (i : Fin w219224) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)}) : ℤ) = ∑ a, (m - w a + 1) := by
  classical
  set B := ∑ a, (m - w a + 1).toNat
  set s : Finset (Fin w219224 × ℕ) :=
    (Finset.univ ×ˢ Finset.range B).filter (fun z => w z.1 + z.2 ≤ m) with hs
  have hB : ∀ i, (m - w i + 1).toNat ≤ B := fun i =>
    Finset.single_le_sum (f := fun a => (m - w a + 1).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have w181343 : {f | ∃ (i : Fin w219224) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)} =
      Set.range (fun z : s => (T ^ z.1.2) (b z.1.1)) := by
    ext f
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      have h1 := hB i
      refine ⟨⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (by omega)⟩, hij⟩⟩, rfl⟩
    · rintro ⟨⟨⟨i, j⟩, hz⟩, rfl⟩
      exact ⟨i, j, (Finset.mem_filter.1 hz).2, rfl⟩
  have w382661 : LinearIndependent ℂ (fun z : s => (T ^ z.1.2) (b z.1.1)) :=
    hli.comp (fun z : s => z.1) Subtype.val_injective
  have w741467 : ∀ a, (Finset.range B).filter (fun j : ℕ => w a + j ≤ m) =
      Finset.range (m - w a + 1).toNat := by
    intro a
    have h1 := hB a
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard : s.card = ∑ a, (m - w a + 1).toNat := by
    rw [hs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_boole, w741467 a, Finset.card_range]
    simp
  rw [w181343, finrank_span_eq_card w382661, Fintype.card_coe, hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hm a
  omega

omit T b w in
theorem w987939 (F : ℤ → Submodule ℂ M) (hF : Monotone F) (m₀ : ℤ) (h0 : F m₀ = ⊥)
    (ι : Type) [Fintype ι] (hL : ∀ m, ∃ L : F (m + 1) →ₗ[ℂ] (ι → ℂ), ∀ f, L f = 0 → (f : M) ∈ F m) :
    ∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
  have w424931 : ∀ m, Module.Finite ℂ (F m) → Module.Finite ℂ (F (m + 1)) ∧
      Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
    intro m hm
    obtain ⟨L, hL⟩ := hL m
    let j : LinearMap.ker L →ₗ[ℂ] F m :=
      { toFun := fun f => ⟨f.1.1, hL f.1 f.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hj : Function.Injective j := by
      intro f g hfg
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : F m => (x : M)) hfg
    have : Module.Finite ℂ (LinearMap.ker L) := Module.Finite.of_injective j hj
    have hfg : (⊤ : Submodule ℂ (F (m + 1))).FG := by
      refine Submodule.fg_of_fg_map_of_fg_inf_ker L ?_ ?_
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq]
        exact Module.Finite.iff_fg.1 inferInstance
    have : Module.Finite ℂ (F (m + 1)) := ⟨hfg⟩
    refine ⟨inferInstance, ?_⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.ker L) ≤ Module.finrank ℂ (F m) :=
      LinearMap.finrank_le_finrank_of_injective hj
    have h3 : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card ι := by
      calc Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (ι → ℂ) :=
            Submodule.finrank_le _
        _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
    omega
  have hfin : ∀ m, Module.Finite ℂ (F m) := by
    intro m
    rcases le_or_gt m m₀ with h | h
    · have : F m = ⊥ := le_bot_iff.1 (h0 ▸ hF h)
      rw [this]; infer_instance
    · refine Int.le_induction (motive := fun m _ => Module.Finite ℂ (F m)) ?_ ?_ m h.le
      · rw [h0]; infer_instance
      · intro n _ hn
        exact (w424931 n hn).1
  exact fun m => ⟨Module.Finite.iff_fg.1 (hfin m), (w424931 m (hfin m)).2⟩

end w851393

section w198344
variable {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem w848610 (hE : C.w038698 β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ w729691 C β e σ ν m) (j : ℕ) :
    (fun x => C.p x 0) ^ j * f ∈ w729691 C β e σ ν (m + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have := w207115 hE ih
    rw [show m + ((j + 1 : ℕ) : ℤ) = m + j + 1 by push_cast; ring, pow_succ', mul_assoc]
    exact this

theorem w914843 (hE : C.w038698 β e σ r) {w219224 : ℕ} (b : Fin w219224 → w212937 C β e σ ν)
    (hli : LinearIndependent ℂ (fun z : Fin w219224 × ℕ => (Top hE ^ z.2) (b z.1)))
    (Q : Fin w219224 → Polynomial ℂ)
    (h : ∑ a, (fun x => (Q a).eval (C.p x 0)) * ((b a : w212937 C β e σ ν) : X → ℂ) = 0) :
    ∀ a, Q a = 0 :=
  w306524 (Top hE) b hli Q (by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simpa only [w109156] using h)

theorem w173679 (hE : C.w038698 β e σ r) {w219224 : ℕ} (b : Fin w219224 → w212937 C β e σ ν) (w : Fin w219224 → ℤ)
    (w477261 : ∀ m, (w729691 C β e σ ν m).comap (w212937 C β e σ ν).subtype = Submodule.span ℂ
      {f | ∃ (i : Fin w219224) (j : ℕ), w i + j ≤ m ∧ f = (Top hE ^ j) (b i)})
    (m : ℤ) (g : X → ℂ) (hg : g ∈ w729691 C β e σ ν m) : ∃ P : Fin w219224 → Polynomial ℂ,
      g = ∑ a, (fun x => (P a).eval (C.p x 0)) * ((b a : w212937 C β e σ ν) : X → ℂ) ∧
      ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  obtain ⟨P, hP, hc⟩ := w042636 (Top hE) b w _ w477261 m ⟨g, w460200 m hg⟩ hg
  refine ⟨P, ?_, hc⟩
  have := congrArg Subtype.val hP
  rw [Submodule.coe_sum] at this
  simpa only [w109156] using this

end w198344

end w871128

open w871128 in
theorem w871128 : w357736 := by
  intro L S w506671 X _ C k β e σ r ν hC hE
  classical
  let M := w212937 C β e σ ν
  let T : Module.End ℂ M := Top hE
  let F : ℤ → Submodule ℂ M := fun m => (w729691 C β e σ ν m).comap M.subtype
  have w908669 : Monotone F := fun m m' h => Submodule.comap_mono (w525566 h)
  have hiff : ∀ m (f : M), T f ∈ F (m + 1) ↔ f ∈ F m := by
    intro m f
    obtain ⟨m', hm'⟩ := w048422.1 f.2
    exact ⟨fun h => w252245 hE hm' h, fun h => w207115 hE h⟩
  obtain ⟨m₀, hm₀⟩ := w965572 (ν := ν) L S hC hE
  have hbot : F m₀ = ⊥ := by
    ext f
    simp only [F, hm₀, Submodule.mem_comap, Submodule.mem_bot, Submodule.subtype_apply]
    exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  have w264725 : ∀ f : M, ∃ m, f ∈ F m := fun f => w048422.1 f.2
  have w015207 := w987939 F w908669 m₀ hbot (Σ i : {i : Fin k // β i = none}, Fin (e i.1))
    (fun m => by
      obtain ⟨w779333, w169742⟩ := w134276 (ν := ν) L hC hE m
      exact ⟨w779333 ∘ₗ (Submodule.comapSubtypeEquivOfLe (w460200 (m + 1))).toLinearMap,
        fun f hf => w169742 _ hf⟩)
  rw [w945978 L hC hE] at w015207
  obtain ⟨w219224, b, w, hk, hbw, hli, w477261⟩ := w506671 M T F C.v957260 w908669 hiff ⟨m₀, hbot⟩ w264725 w015207
  obtain ⟨w545084, w315680⟩ := w330767 hC
  have hfin : ∀ ξ, Fintype (C.v288850 ξ) := fun ξ => (hC.2.2.2 ξ).fintype
  let Φ : ∀ ξ, (Fin w219224 → ℂ) →ₗ[ℂ] (C.v288850 ξ → ℂ) := fun ξ =>
    { toFun := fun c x => ∑ a, c a * (b a : X → ℂ) x
      map_add' := fun c d => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => by ext x; simp [Finset.mul_sum, mul_assoc] }
  have hΦ : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → Function.Surjective (Φ ξ) := by
    intro ξ hξ v
    have := hfin ξ
    have hδ : ∀ y : C.v288850 ξ, ∃ c : Fin w219224 → ℂ, ∀ x : C.v288850 ξ,
        ∑ a, c a * (b a : X → ℂ) x = if x = y then 1 else 0 := by
      intro y
      have hy : C.p y.1 = ξ := Set.mem_singleton_iff.1 y.2.2
      obtain ⟨m, g, hg, hg1, hg0⟩ := w321951 (ν := ν) L S hC hE y.1 y.2.1
      obtain ⟨P, hP, -⟩ := w173679 hE b w w477261 m g hg
      refine ⟨fun a => (P a).eval (ξ 0), fun x => ?_⟩
      have hx := congrFun hP x.1
      have hpx : C.p x.1 0 = ξ 0 := by rw [Set.mem_singleton_iff.1 x.2.2]
      simp only [Finset.sum_apply, Pi.mul_apply, hpx] at hx
      rw [← hx]
      split_ifs with hxy
      · rw [hxy]; exact hg1
      · exact hg0 x.1 (by rw [hy]; exact x.2) (fun h => hxy (Subtype.ext h))
    choose w439957 w163256 using hδ
    refine ⟨∑ y, v y • w439957 y, ?_⟩
    ext x
    change ∑ a, (∑ y, v y • w439957 y) a * (b a : X → ℂ) x.1 = v x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, w163256]
    simp
  have hcard : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → ∀ _ : Fintype (C.v288850 ξ),
      Module.finrank ℂ (C.v288850 ξ → ℂ) = C.v957260 := by
    intro ξ hξ _
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (L.w793227 1 X C hC).2.1 ξ hξ
  have w058584 : w219224 = C.v957260 := by
    apply le_antisymm hk
    have := hfin w545084
    have := LinearMap.finrank_range_le (Φ w545084)
    rw [LinearMap.range_eq_top.2 (hΦ w545084 w315680), finrank_top, hcard w545084 w315680 (hfin w545084),
      Module.finrank_fin_fun] at this
    exact this
  subst w058584
  refine ⟨fun a => (b a : X → ℂ), w, fun a => hbw a, ?_, fun c => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, w a ≤ N := ⟨(∑ a, |w a|).toNat, fun a =>
      le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (f := fun a => |w a|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ a)) (Int.self_le_toNat _))⟩
    refine Filter.eventually_atTop.2 ⟨N, fun m hm => ?_⟩
    have h1 : dim (w807118 C β e σ ν (m : ℤ)) = Module.finrank ℂ (F m) := by
      unfold dim
      change Module.finrank ℂ (Submodule.span ℂ (w729691 C β e σ ν m : Set (X → ℂ))) = _
      rw [Submodule.span_eq]
      exact (Submodule.comapSubtypeEquivOfLe (w460200 (ν := ν) (m : ℤ))).finrank_eq.symm
    rw [h1, w477261]
    refine w599252 T b w hli m (fun a => ?_)
    have := hN a
    have : (N : ℤ) ≤ m := by exact_mod_cast hm
    omega
  · intro ξ hξ hc
    have := hfin ξ
    have hinj : Function.Injective (Φ ξ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_fin_fun, hcard ξ hξ (hfin ξ)])).2 (hΦ ξ hξ)
    apply hinj
    rw [map_zero]
    ext x
    exact hc x.1 x.2
  · intro z hz hc
    let f : X → ℂ := ∑ a, c a • (b a : X → ℂ)
    have hfM : f ∈ w212937 C β e σ ν := by
      have := (∑ a, c a • b a).2
      simpa [f, Submodule.coe_sum] using this
    obtain ⟨m, hm⟩ := w048422.1 hfM
    obtain ⟨g, hg, hfg⟩ := w174884 hC hE hz hm (fun i hi => by
      have := hc i hi
      convert this using 1
      ext s
      simp [f, Finset.sum_apply])
    obtain ⟨P, hP, -⟩ := w173679 hE b w w477261 m g hg
    have key := w914843 hE b hli
      (fun a => Polynomial.C (c a) - (Polynomial.X - Polynomial.C z) * P a) (by
        ext x
        have h1 := hfg x
        have h2 := congrFun hP x
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at h1 h2
        simp only [Finset.sum_apply, Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← h2, h1]; ring)
    funext a
    have := congrArg (Polynomial.eval z) (key a)
    simpa using this
  · intro hc
    by_contra w713276
    have hS : (Finset.univ.filter fun a => c a ≠ 0).Nonempty := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 w713276
      exact ⟨a, by simpa using ha⟩
    let W := (Finset.univ.filter fun a => c a ≠ 0).sup' hS w
    have hW : ∀ a, c a ≠ 0 → w a ≤ W := fun a ha => Finset.le_sup' w (by simpa using ha)
    let f : X → ℂ := ∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * (b a : X → ℂ))
    have hf : f ∈ w729691 C β e σ ν W := by
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : c a = 0
      · simp [ha]
      · refine Submodule.smul_mem _ _ ?_
        have := w848610 hE (hbw a) (W - w a).toNat
        rwa [show w a + ((W - w a).toNat : ℤ) = W by have := hW a ha; omega] at this
    have hf' := w280139 hE hf (fun i hi =>
      w673814 (hc i hi) (w570060 hE c (fun a => (b a : X → ℂ)) w W hW i hi))
    obtain ⟨P, hP, w639332⟩ := w173679 hE b w w477261 (W - 1) f hf'
    have key := w914843 hE b hli
      (fun a => Polynomial.C (c a) * Polynomial.X ^ (W - w a).toNat - P a) (by
        ext x
        have h2 := congrFun hP x
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
          Pi.pow_apply] at h2
        simp only [Finset.sum_apply, Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, mul_assoc]
        rw [← h2, sub_self])
    obtain ⟨a, ha⟩ := hS
    have hca : c a ≠ 0 := by simpa using ha
    have h3 := congrArg (fun q => Polynomial.coeff q (W - w a).toNat) (key a)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h3
    rw [w639332 a _ (by have := hW a hca; omega)] at h3
    exact hca (by simpa using h3)

end w439130.w705092.v028199
