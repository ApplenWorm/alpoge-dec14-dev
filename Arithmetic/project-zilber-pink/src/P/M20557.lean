module
public import P.M33943
public import P.M91076
public import P.M10878
public import P.M37865
public import P.M26377
public import P.M67300
public import P.M04298
public import P.M43210
public import P.M29024
public import P.M52070
public import P.M28180
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w871671
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : w131897 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : w131897 → ZMod (p ^ n)}


theorem w946578 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (w099946 p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem w297581 {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (w883580.v036057 p f μ : ℝ)) (w099946 p) := by
  refine w946578 (p := p) (measurable_coe_nnreal_real.comp (hf.indicator w196528)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

theorem w339580 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (w868153 U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem w159508 (hW : w356041) {U : Set ℝ} (hUI : U ⊆ v383305 p) (μ : ℝ) : (w868153 U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [w868153, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [w868153, Set.indicator_of_notMem hμ]

theorem w602857 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) :
    Integrable (fun μ => (w868153 U μ : ℝ)) (w099946 p) :=
  w946578 (p := p) (measurable_coe_nnreal_real.comp (w339580 hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact w159508 hW hUI μ

omit [Fact p.Prime] in
theorem w391215 {U : Set ℝ} (hUI : U ⊆ v383305 p) {μ : ℝ} (hμ : μ ∉ v383305 p) : w868153 U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [w868153, Set.indicator_of_notMem this]

theorem w410319 (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem w483432 {L₁ L₂ : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L₁ L₂) (hE : w369767 (v908891 E₁ E₂)) :
    w369767 (v908891 L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact w352282.w374796 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem w003311 {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : w849085 n (w398937 j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold w398937; split_ifs
    · exact hm
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact hB μ
    · simp
  · unfold w398937; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold w398937; funext μ; simp [show ¬ m < j by omega]

theorem w667908 {L₁ : w131897 → ZMod (p ^ n)} (hW : w356041) (hL : w369767 L₁) (t : ℝ≥0) :
    t • w851296 W L₁ = w255659 S n (w398937 n fun _ => t) L₁ := by
  have h1 := w206136 S hW (le_refl n) hL
  have w418967 : v040221 p n ∘ L₁ = L₁ := by funext ω; simp [v040221]
  rw [w418967] at h1
  have hs := w524991 S (w003311 (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • w398937 n (fun _ => (1 : ℝ≥0)) = w398937 n (fun _ => t) := by
    funext i μ
    simp only [w398937, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem w597265 {φ : ℕ → ℝ → ℝ≥0} (hφ : w849085 n φ) (hE : w369767 (v908891 E₁ E₂))
    (hF : w999350 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : w131897 → Δ'} (hZ' : Indep L Z') :
    t * v296260 p n φ ≤ w530770 (t • w851296 W (v908891 L Z')) (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← w714012 S hφ hE v, w685585 S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have w257914 := w483432 hF hE
  have h1 := w828581 (t • w851296 W (v908891 L Z')) (w255659 S n φ L) (w255659 S n φ L')
  rw [w126598, w126598, w186632 S hφ w257914.v206528 hZ'] at h1
  have hu : w406324 (w851296 W (v908891 L Z')) := (w866599 (Loc.v908891 hZ'.1 hZ'.2.1)).w982659 (Loc.v908891 hZ'.1 hZ'.2.1)
  have h2 := w086207 S hφ w257914.snd hu
  rw [w044525] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem w701002 {U : Set ℝ} (hUI : U ⊆ v383305 p) (t : ℝ≥0) :
    w025060 p (w883580.v036057 p fun _ => t) (w868153 U) = t * w254600 p (w868153 U) := by
  unfold w025060 w254600
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [w883580.v036057, w868153, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [w868153, Set.indicator_of_notMem hμ]

theorem w805508 {Δ' : Type} {Z' : w131897 → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : w849085 n b) (he : w849085 n e) (hE : w369767 (v908891 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ w530770 (t • w851296 W Z') (w372404 S n b e E₁ E₂ w) := by
  have hl := (w418397 (p := p) hE w).1
  have hu : w406324 (w851296 W Z') := (w866599 hZ').w982659 hZ'
  have h1 := w828581 (t • w851296 W Z') (w255659 S n b (w339665 E₁ E₂ w)) (w255659 S n e (w734374 E₁ E₂ w))
  have h2 := w086207 S hb hl.v206528 hu
  have h3 := w086207 S he hl.snd hu
  rw [w044525] at h2 h3
  rw [w126598, w126598] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * w530770 (w851296 W Z') (w255659 S n b (w339665 E₁ E₂ w)) +
      t * w530770 (w851296 W Z') (w255659 S n e (w734374 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem w636430 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (w573381 : v ∉ N) (hF : w999350 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : w131897 → Δ'}
    (hZ' : Indep L Z') :
    m * (t * w254600 p (w868153 U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * w254600 p (w868153 U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (t • w851296 W (v908891 L Z')) (w045069 S n N U m E₁ E₂) := by
  have w257914 := w483432 hF hE
  rw [(w878789 hZ').1, w658576, w667908 S hW w257914.v206528 t]
  have hb := w628217.w935685 (w045069 S n N U m E₁ E₂) (v343061 (K := w702044 p) p v)
    (w255659 S n (w398937 n fun _ => t) L) (t • w851296 W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, w868153 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (w930454 hμ).2
    · simp [w868153, Set.indicator_of_notMem hμ]⟩
  have hg := w478053 S hW hU hUI hm hk hE (t • w851296 W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, w530770 (t • w851296 W Z')
      (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact w805508 S hZ'.2.1 t (w003311 (w339580 hU) hgb (by omega))
      (w003311 (w339580 hU) hgb (by omega)) hE w
  have hpb := w084121 S hW hU hUI hlo w930454 hm hk hE w573381 hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [w701002 hUI] at hpb
  linarith


theorem w659488 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (w441589 N d m) := by
  unfold w441589
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem w687995 (hW : w356041) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ v383305 p) : (w441589 N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold w441589
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem w080115 {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (w005232 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(w441589 N (a₁ - c₁) m μ : ℝ) - w441589 N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (w283802 (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := w410319 (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(w005232 v).1, (w005232 v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem w969553 {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (w005232 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(w994188 N a₁ c₁ m μ : ℝ) - w994188 N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (w005232 OnePoint.infty).1
  by_cases hμ : μ ∈ v383305 p
  · simp only [w994188, w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := w080115 (N := N) m μ w005232
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (w005232 v).1
          have h2 := (w005232 v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := w410319 (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (w441589 N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (w441589 N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [w994188, w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem w971781 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {w201609 w217210 D : ℝ}
    (hCf : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ w201609) (w376090 : ∀ μ ∈ v383305 p, (g μ : ℝ) ≤ w217210) (hD : 0 ≤ D)
    (h : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ g μ + D) :
    w254600 p (w883580.v036057 p f) ≤ w254600 p (w883580.v036057 p g) + D * (w099946 p).real Set.univ := by
  unfold w254600
  have hi := (w297581 hg w376090).add (integrable_const D)
  calc ∫ μ, (w883580.v036057 p f μ : ℝ) ∂w099946 p ≤ ∫ μ, ((w883580.v036057 p g μ : ℝ) + D) ∂w099946 p := by
        refine integral_mono (w297581 hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ v383305 p
        · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [w883580.v036057, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (w883580.v036057 p g μ : ℝ) ∂w099946 p + D * (w099946 p).real Set.univ := by
        rw [integral_add (w297581 hg w376090) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem w922977 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {w201609 w217210 D : ℝ}
    (hCf : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ w201609) (w376090 : ∀ μ ∈ v383305 p, (g μ : ℝ) ≤ w217210) (hD : 0 ≤ D)
    (h : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p fun μ => min t μ.toNNReal) ≤
      w025060 p (w883580.v036057 p g) (w883580.v036057 p fun μ => min t μ.toNNReal) + D * t * (w099946 p).real Set.univ := by
  unfold w025060
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have w554065 : Measurable fun μ => (w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator w196528)
  have w728137 : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ v383305 p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((w883580.v036057 p F μ * w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (w099946 p) := by
    intro F hF C hC
    refine w946578 (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator w196528)).mul w554065
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have hi := (w728137 hg w376090).add (integrable_const (D * t))
  calc ∫ μ, ((w883580.v036057 p f μ * w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂w099946 p
        ≤ ∫ μ, (((w883580.v036057 p g μ * w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂w099946 p := by
        refine integral_mono (w728137 hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ v383305 p
        · have e1 : (w883580.v036057 p f μ : ℝ) = f μ := by simp [w883580.v036057, Set.indicator_of_mem hμ]
          have e2 : (w883580.v036057 p g μ : ℝ) = g μ := by simp [w883580.v036057, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [w883580.v036057, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (w728137 hg w376090) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem w324403 {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, w849085 n (a₁ w))
    (hc : ∀ w, w849085 n (c₁ w)) (m : ℕ) :
    Measurable (w994188 N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ v383305 p, (w994188 N a₁ c₁ m μ : ℝ) ≤ C := by
  choose w672824 w674354 using fun w => (ha w).2.1
  choose w708367 hBc using fun w => (hc w).2.1
  have hg := w659488 (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((w672824 w : ℝ) + w708367 w), fun μ hμ => ?_⟩⟩
  · unfold w994188
    refine Measurable.indicator ?_ w196528
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [w994188, w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - w441589 N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((w672824 w : ℝ) + w708367 w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (w674354 w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - w441589 N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end w883580.w871671
