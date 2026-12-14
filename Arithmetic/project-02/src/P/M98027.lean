import P.M05259
import P.M28784

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace w439130.w705092.Cone
open w772194 (w142498)

private lemma w557297 {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma w268897 {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n) (c : ℂ) :
    U.w418478 fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma w922266 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ w439130.w705092.v728589 W x := by
  simp only [w439130.w705092.v728589, w142498]
  positivity

private lemma w277521 {X : Type} {n : ℕ} (U : w166840 X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.v296260 g ≤ K * U.v296260 g' := by
  unfold w166840.v296260
  calc ∫⁻ ξ, ∑' x : U.v288850 ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.v288850 ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.v288850 ξ, g' x := lintegral_const_mul' _ _ hK

private lemma w328425 {k m : ℕ} (hk : 0 < k) {C₁ C w402631 s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {w409063 hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * w402631)) :
    ‖w409063 * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(w402631 + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖w409063‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have w099882 : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases w029106 : fx = 0
  · by_cases hF0 : w409063 = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [w029106, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 w029106) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖w409063 * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(w402631 + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖w409063 * hx ^ m‖ ^ 2 * Real.exp (-(w402631 + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖w409063 * hx ^ m‖ ^ 2), w099882]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖w409063‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖w409063‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖w409063‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, w099882 w409063]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-w402631) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp w402631 := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * w402631)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp w402631 := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp w402631) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖w409063 * hx ^ m‖ ^ 2 * Real.exp (-(w402631 + m * Real.log (1 + s))) =
      ‖w409063‖ ^ 2 * (Real.exp (-w402631) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖w409063‖ ^ 2 * (Real.exp (-w402631) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖w409063‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem w114950 : w647774 := by
  intro h n r X _ U y b Λ hU hy hind hΛ w466425
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have w232779 : ∀ i, U.w418478 (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using w268897 U 1
    · simpa [W] using hy j
  have w806756 : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have w405181 : ∀ x, w439130.w705092.v728589 W x = 1 + w439130.w705092.v728589 y x := by
    intro x
    simp [w439130.w705092.v728589, w142498, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, w879032, w146983, w661344⟩ :=
    h.w727006.w265628 n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU w232779 w806756
  obtain ⟨-, -, -, hcov⟩ := h.w727006.change n X U V J hU w879032
  obtain ⟨w649953, ⟨x₁, hx₁⟩, ⟨h', w319595, w833412, -⟩, w159164, -, w513829, -⟩ := w879032
  obtain ⟨-, w903666, -, -, hadj⟩ := hcov X id 1 (w557297 U)
  obtain ⟨-, -, -, -, -, hcont, w692779, -⟩ := h.w727006.w793227 n X U hU.1
  obtain ⟨k, hk, f, ⟨w519843, w888781, C₁, hfC⟩, w029106⟩ := w466425
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra w713276
    simp only [not_exists, not_and, not_not] at w713276
    refine w029106 (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [w713276 x hx, w888781 x hx]
  have w785401 : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [w833412] at hx₁; exact hx₁
  obtain ⟨x₀, w124236, w926414⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have w005232 := (w692779 hU.2.isPreconnected f w519843 hfne).1 w785401.1
    have := mem_closure_iff_nhdsWithin_neBot.1 w005232
    have w000881 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' w319595.1 x₁ w785401.1) w785401.2)
    obtain ⟨x₀, hx₀, w235412⟩ := (w000881.and self_mem_nhdsWithin).exists
    exact ⟨x₀, w235412, hx₀⟩
  have w342418 : x₀ ∈ V.Ω := by rw [w833412]; exact ⟨w124236.1, w926414⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have w615162 : ∀ x, w439130.w705092.v728589 (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [w439130.w705092.v728589, w142498]
  obtain ⟨F, ⟨w490864, w739090, w857705⟩, w203289, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ w649953 (fun _ => w903666 f w519843) (by positivity) x₀ w342418
      (by rw [w615162]; exact pow_pos (norm_pos_iff.2 w124236.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + w439130.w705092.v728589 y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => w439130.w705092.v728589 y x) U.Ω := by
      simp only [w439130.w705092.v728589, w142498]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [w922266 y x] : (0 : ℝ) < 1 + w439130.w705092.v728589 y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have w082127 : G ∈ V.v179057 φ := by
    refine ⟨fun O σ hs => (w490864 O σ hs).mul (((w159164 hh w146983).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, w739090 x hx], ?_⟩
    refine lt_of_le_of_lt (w277521 V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w857705)
    obtain ⟨-, -, hN⟩ := w661344 x hx
    have hxU : x ∈ U.Ω := by rw [w833412] at hx; exact hx.1
    have hs0 := w922266 y x
    have hN' : ‖hh x‖ ^ 2 * (1 + w142498 (V.p x)) ≤ max C 1 * (1 + w439130.w705092.v728589 y x) := by
      rw [w405181] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := w328425 (m := n + 1) (w409063 := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [w142498]; positivity) hN' (hf' x hxU)
    simp only [w166840.v434556, w615162]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, w839725⟩ := (hadj φ hφc).1 G w082127
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := w839725 x₀ w342418
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, w203289, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((w661344 x₀ w342418).1)) (w513829 x₀ w342418) this.symm

end w439130.w705092.Cone
