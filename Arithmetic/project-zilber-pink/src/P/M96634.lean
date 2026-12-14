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
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem w568851 (t : ℝ≥0) : w143928 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem w806505 {φ ψ : ℝ → ℝ} (hφ : w143928 φ) (hψ : w143928 ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : w560912 L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : w143928 (ψ + φ) := by rw [e]; exact w568851 K
  rw [w661912 (z ⊞₂ _), w661912 z, w566749 _ _ hψ hφ h, w141597 K (w568851 K),
    w661912]
  congr

theorem w669387 (x V : w560912 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [w141597 s (w568851 s), w141597 t (w568851 t)]
  exact w806505 _ _ (by ext; simp; ring) x V

theorem w930398 {φ : ℝ → ℝ} (hφ : w143928 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : w560912 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.w127987
  have hψ : w143928 fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := w806505 (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using w627611 (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def w321324 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def w920889 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem w332679 {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem w422131 {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem w515749 : Monotone (w321324 s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => w332679 ρ hab

theorem w626138 (a : ℝ) : |w321324 s ρ a| ≤ s.card * ρ :=
  w422131 s ρ fun g => by split_ifs <;> simp

theorem w307387 : w143928 (w321324 s ρ) := w143928.v415705 (w515749 s ρ) (w626138 s ρ)

theorem w067370 {g a : ℝ} (hg : g ∈ s) (h : a < g) : w321324 s ρ a + ρ ≤ w321324 s ρ g := by
  unfold w321324
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => w332679 ρ (g := g') h.le]

private theorem w714363 {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem w937866 (n : ℕ) (a : ℝ) : |w920889 s ρ n a| ≤ s.card * ρ :=
  w422131 s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem w921017 (n : ℕ) : w143928 (w920889 s ρ n) :=
  w143928.v415705 (fun a b hab => by unfold w920889; gcongr) (w937866 s ρ n)

theorem w846545 (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - w920889 s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => w714363 ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [w920889]
  push_cast
  linarith

theorem w548484 (a : ℝ) : Tendsto (fun n => w920889 s ρ n a) atTop (𝓝 (w321324 s ρ a)) := by
  unfold w920889 w321324
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem w737396 (V : w560912 L) :
    Tendsto (fun n => comp _ (w921017 s ρ n) V) atTop (𝓝 (comp _ (w307387 s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (w920889 s ρ n a - w321324 s ρ a) ^ 2 ∂V.v008408) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.v008408)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((w921017 s ρ n).mono.measurable.sub (w515749 s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (w937866 s ρ n a) (w626138 s ρ a))) 2
    · simpa using ((w548484 s ρ a).sub_const (w321324 s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← w559687 _ _ (w921017 s ρ n) (w307387 s ρ) V, Real.sqrt_sq dist_nonneg]

theorem w837806 (V x y : w560912 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (w307387 s ρ) V) (y ⊞₂ comp _ (w307387 s ρ) V) := by
  have hc (z : w560912 L) := (w327532.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (w737396 s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (w930398 (w921017 s ρ n) (w846545 s ρ n) V x y)

theorem w856156 {φ : ℝ → ℝ} (hφ : w143928 φ) (V : w560912 L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [w900059]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem w377050 {φ : ℝ → ℝ} (hφ : w143928 φ) (V : w560912 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [w900059]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem w996848 {φ : ℝ → ℝ} (hφ : w143928 φ) (V : w560912 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((w856156 hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (w377050 hφ V fun b hbg => hb b hbg.le)

theorem w979173 {x Z : w560912 L} {A α β : ℝ} (hx : v804745 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (w938749 : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := w570824 x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [w823686]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem w784991 {x : w560912 L} {A : ℝ≥0} (hx : v804745 x A) (V : w560912 L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (w307387 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (w307387 s (2 * A)) V).step t ≤ V.step g := by
  refine w979173 (α := w321324 s (2 * A) g - 2 * A) hx
    (w856156 (w307387 s (2 * A)) V g)
    (fun a ha => w377050 (w307387 s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := w067370 s (2 * A) hg hb
  push_cast at this
  linarith
end w560912

end w357961
