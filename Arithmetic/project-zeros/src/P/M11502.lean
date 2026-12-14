module

public import P.M60512

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w560912
variable {L : Type*} [w694147 L]

theorem w109970 {x y : w560912 L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) :
    w663959 x y = x.v008408.map fun s => (s, φ s) := by
  refine w560912.w562734 x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, preimage_id']
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · simp [(eq_univ_of_forall h1 : φ ⁻¹' Ici b = univ), h2, ← w560912.w212221, measureReal_def]
  · simp [(eq_empty_of_forall_notMem fun s => (h1 s).not_ge : φ ⁻¹' Ici b = ∅), h2, w694147.val_bot]
  · rw [show φ ⁻¹' Ici b = Ici c from ext h1, Ici_inter_Ici, h2, ← x.anti.map_sup, ← w560912.w212221,
      measureReal_def]

def w623496 (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem w826852 (A δ : ℝ) : Measurable (w623496 A δ) := by
  unfold w623496
  fun_prop

theorem w060926 (x : w560912 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    w663959 x ((x.v189190 δ 0 hδ).v311397 A) = x.v008408.map fun s => (s, w623496 A δ s) := by
  refine w109970 (w826852 _ _) fun b => ?_
  have key (s : ℝ) : b ≤ δ * ⌊s / δ⌋ ↔ δ * ⌈b / δ⌉ ≤ s := by
    rw [← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  simp only [w560912.w664324, w560912.w722726, zero_add, sub_zero]
  split_ifs with h1 h2
  · exact Or.inl ⟨fun s => h1.trans (le_max_left _ _), rfl⟩
  · exact Or.inr (Or.inr ⟨_, fun s => by simp [w623496, h1, h2, key], rfl⟩)
  · exact Or.inr (Or.inl ⟨fun s => by simp [w623496, not_le.1 h1, not_le.1 h2], rfl⟩)

theorem w589774 {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) :
    |s - w623496 A δ s| ≤ δ + max (|s| - A) 0 := by
  have h1 : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h2 := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one (s / δ))
  rw [abs_le, w623496]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self s, neg_abs_le s]

theorem w828932 {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - w623496 n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) (s : ℝ) : |s - w623496 n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 :=
    w589774 n.cast_nonneg (by positivity) s
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
    (F := fun (n : ℕ) s => (s - w623496 n (1 / (n + 1)) s) ^ 2) (fun s => 2 + 2 * s ^ 2)
    (fun n => ((measurable_id.sub (w826852 _ _)).pow_const 2).aestronglyMeasurable)
    ((integrable_const 2).add (hμ.integrable_sq.const_mul 2))
    (fun n => .of_forall fun s => by
      have h : |s - w623496 n (1 / (n + 1)) s| ≤ 1 + |s| := (hb n s).trans (add_le_add
        (div_le_one_of_le₀ (by simp) (by positivity)) (max_le (by simp) (abs_nonneg s)))
      simp only [norm_pow, Real.norm_eq_abs]
      nlinarith [abs_nonneg (s - w623496 n (1 / (n + 1)) s), sq_abs s, sq_nonneg (|s| - 1)])
    (.of_forall fun s => by
      have h := squeeze_zero (fun _ => abs_nonneg _) (hb · s) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          (tendsto_nhds_of_eventually_eq
            (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |s|).mono
              fun n hn => max_eq_right (sub_nonpos.2 hn))))
      simpa using h.pow 2)

theorem w023095 (x : w560912 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    w823143 x ((x.v189190 δ 0 hδ).v311397 A) ^ 2 = ∫ s, (s - w623496 A δ s) ^ 2 ∂x.v008408 := by
  rw [w616879, w060926 x A hδ]
  exact integral_map (measurable_id.prodMk (w826852 _ _)).aemeasurable (by fun_prop)

theorem w318948 (x : w560912 L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.v189190 δ 0 hδ).v311397 A).step).Finite := by
  refine (({⊤, ⊥} : Set L).toFinite.union
    ((Set.finite_Icc ⌈-(A : ℝ) / δ⌉ ⌈(A : ℝ) / δ⌉).image fun k : ℤ => x.step (δ * k))).subset ?_
  rintro _ ⟨b, rfl⟩
  simp only [w560912.w664324, w560912.w722726, zero_add, sub_zero]
  split_ifs with h1 h2 <;> simp
  exact Or.inr ⟨_, ⟨Int.ceil_mono (by gcongr; linarith), Int.ceil_mono (by gcongr)⟩, rfl⟩

theorem w095859 (x : w560912 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : w560912 L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ w823143 x y < ε := by
  obtain ⟨n, hn⟩ := ((w828932 (w560912.w292617 x)).eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2))).exists
  have hδ : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine ⟨(x.v189190 _ 0 hδ).v311397 n, w318948 x hδ _, fun a => ?_, ?_⟩
  · simp only [w560912.w664324]
    split_ifs <;> simp
  · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [w023095, NNReal.coe_natCast])

end w357961.w371586
