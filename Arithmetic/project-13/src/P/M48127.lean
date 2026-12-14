module

public import P.M02502

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

theorem w068773 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : w560912 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [w694147.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', w694147.w140345 anti.directed_le]
  exact w905682 (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem w328477 {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem w992893 (x y : w560912 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (w663959 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (w663959 x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← w068773 (μ := w663959 x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [w076839, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, w328477 hU]
  rw [← w068773 y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, w328477 hV]

theorem w658064 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x y : w560912 L) :
    w663959 (comp φ hφ x) (comp ψ hψ y) = (w663959 x y).map fun p => (φ p.1, ψ p.2) :=
  w562734 _ _ fun a b => by
    have w766448 : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply w766448 (measurableSet_Ici.prod measurableSet_Ici), w900059, w900059,
      ← w992893 x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem w494806 (x : w560912 L) : w663959 x x = x.v008408.map fun a => (a, a) :=
  w562734 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← w212221,
      ← Ici_inter_Ici]
    rfl

theorem w276239 (x : w560912 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem w745800 (t : ℝ≥0) : w143928 fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  w127987 := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem w967083 (t : ℝ≥0) (x : w560912 L) : v563462 t x = comp _ (w745800 t) x := by
  ext a
  rw [w900059]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w994537, ite_eq_left rfl, w683294]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [w803702 ht, ← w276239]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem w895427 (s t : ℝ≥0) (x y : w560912 L) :
    w663959 (v563462 s x) (v563462 t y) = (w663959 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [w967083, w967083, w658064]

theorem w434915 : w143928 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem v637671 (x : w560912 L) : comp id w434915 x = x := w560912.ext (funext fun a => w276239 x a)

theorem w875107 {U : Set ℝ} (hU : IsUpperSet U) : w143928 (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  w127987 := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem w057889 (x : w560912 L) {U : Set ℝ} (hU : IsUpperSet U) :
    v777704 (⨆ b ∈ U, x.step b) = comp _ (w875107 hU) x := by
  ext a
  rw [w900059]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [w810909 _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [w429276 _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [w768250 _ h₁, none]

end w357961.w560912.w575358
