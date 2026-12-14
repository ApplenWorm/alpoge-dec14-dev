module

public import P.M02502

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

private theorem w171422 {U : Set ℝ} (w713276 : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases w159613 : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := w159613
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at w159613
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (w713276.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := w159613 b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem w183889 {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (w473490 : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (w473490 b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem w068773 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : w560912 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | w713276
  · simp [w694147.val_bot]
  obtain ⟨a, ha, haU, w473490⟩ := w171422 w713276
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from w183889 hs haU w473490,
    w183889 z.anti haU w473490, w694147.w140345 hmono.directed_le]
  exact w905682 (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem w328477 {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem w992893 (x y : w560912 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (w663959 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have w908846 : ∀ a, (w663959 x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← w068773 (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (w076839 x y a) hV.ordConnected,
      ← prod_iUnion₂, w328477 hV]
  rw [inf_comm, ← w068773 (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [w908846, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, w328477 hU]

theorem w658064 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x y : w560912 L) :
    w663959 (comp φ hφ x) (comp ψ hψ y) = (w663959 x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine w562734 _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, w900059, w900059]
  exact w992893 x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem w494806 (x : w560912 L) : w663959 x x = x.v008408.map fun a => (a, a) := by
  refine w562734 _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, w212221]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem w276239 (x : w560912 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem w745800 (t : ℝ≥0) : w143928 fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem w967083 (t : ℝ≥0) (x : w560912 L) : v563462 t x = comp _ (w745800 t) x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w900059]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [w994537, w683294, ha, x.top]
  · have w181343 : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [w181343, w276239, w803702 ht]

theorem w895427 (s t : ℝ≥0) (x y : w560912 L) :
    w663959 (v563462 s x) (v563462 t y) = (w663959 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [w967083, w967083, w658064]

theorem w434915 : w143928 id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem v637671 (x : w560912 L) : comp id w434915 x = x :=
  w560912.ext (funext fun a => by rw [w900059]; exact w276239 x a)

theorem w875107 {U : Set ℝ} (hU : IsUpperSet U) : w143928 (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem w057889 (x : w560912 L) {U : Set ℝ} (hU : IsUpperSet U) :
    v777704 (⨆ b ∈ U, x.step b) = comp _ (w875107 hU) x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w340612, w900059]
  have w181343 : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at w181343 ⊢ <;> simp [w181343, x.top]

end w357961.w560912.w575358
