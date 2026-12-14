module

public import P.M77897

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466
variable {L : Type*} [w694147 L]

theorem w143928.v415705 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : w143928 φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem w568851 (t : ℝ≥0) : w143928 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem w669387 (x V : w560912 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [w661912, w661912 x, w661912 x, w141597 t (w568851 t), w141597 s (w568851 s),
    w566749 _ _ _ _ (e ▸ w568851 (s + t)), w141597 (s + t) (w568851 _)]
  simp only [e]

theorem w930398 {φ : ℝ → ℝ} (hφ : w143928 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : w560912 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : w143928 fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.w127987
    obtain ⟨C', hC'⟩ := (w568851 K).w127987
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : w560912 L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [w661912 z (comp φ hφ V), w566749 _ _ _ _ (e ▸ w568851 K), w661912 z,
      w141597 K (w568851 K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using w933315 (comp _ hρ V) _ (comp _ hρ V) _

def w321324 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def w920889 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem w515749 : Monotone (w321324 s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem w626138 (a : ℝ) : |w321324 s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem w307387 : w143928 (w321324 s ρ) := .v415705 (w515749 s ρ) (w626138 s ρ)

theorem w067370 {g a : ℝ} (hg : g ∈ s) (h : a < g) : w321324 s ρ a + ρ ≤ w321324 s ρ g := by
  classical
  rw [w321324, w321324, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := w515749 (s.erase g) ρ h.le
  simp only [w321324] at this
  linarith

theorem w937866 (n : ℕ) (a : ℝ) : |w920889 s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem w921017 (n : ℕ) : w143928 (w920889 s ρ n) :=
  .v415705 (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (w937866 s ρ n)

theorem w846545 (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - w920889 s ρ n a := by
  intro a b h
  have w917286 : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : w920889 s ρ n b - w920889 s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [w920889, w920889, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((w917286 _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem w548484 (a : ℝ) : Tendsto (fun n => w920889 s ρ n a) atTop (𝓝 (w321324 s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem w737396 (V : w560912 L) :
    Tendsto (fun n => comp _ (w921017 s ρ n) V) atTop (𝓝 (comp _ (w307387 s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (w920889 s ρ n a - w321324 s ρ a) ^ 2 ∂V.v008408) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.v008408)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((w921017 s ρ n).mono.measurable.sub (w515749 s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [w937866 s ρ n a, w626138 s ρ a])) 2
    · simpa using ((w548484 s ρ a).sub_const (w321324 s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← w559687 _ _ (w921017 s ρ _) (w307387 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.w029257 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((w327532.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem w837806 (V x y : w560912 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (w307387 s ρ) V) (y ⊞₂ comp _ (w307387 s ρ) V) := by
  refine ge_of_tendsto' (((w737396 s ρ V).w029257 x).dist ((w737396 s ρ V).w029257 y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (w930398 _ (w846545 s ρ n) V x y)

theorem w856156 {φ : ℝ → ℝ} (hφ : w143928 φ) (V : w560912 L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem w377050 {φ : ℝ → ℝ} (hφ : w143928 φ) (V : w560912 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem w996848 {φ : ℝ → ℝ} (hφ : w143928 φ) (V : w560912 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (w856156 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => w377050 hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem w979173 {x Z : w560912 L} {A α β : ℝ} (hx : v804745 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (w938749 : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((w570824 x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [w823686]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem w784991 {x : w560912 L} {A : ℝ≥0} (hx : v804745 x A) (V : w560912 L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (w307387 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (w307387 s (2 * A)) V).step t ≤ V.step g := by
  refine w979173 hx (α := w321324 s (2 * A) g - 2 * A) (w856156 _ V g)
    (fun a ha => w377050 _ V fun b hb => ?_) (by simp) t
  have := w067370 s (2 * A) hg hb
  push_cast at this
  linarith
end w560912

end w357961
