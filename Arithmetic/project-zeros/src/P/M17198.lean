module

public import P.M59447

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w205903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w608962 (F : E.w168529) (j : ℕ) : w354910.w662836 E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hβ : 0 < E.g.β := E.g.w751549
  have hη : 0 < E.g.η := E.g.w890138
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have w921895 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have w424931 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.w429338 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le w424931
  have w097204 : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.w228776 n).trans (F.w364546 n)
  have w730263 : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.w158275 t → μ ∈ E.g.w158275 t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [w566519.w158275, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have w036682 : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.w158275 t → (μ ∈ E.w317654 F.i ↔ t ∈ E.v205952 F.i) := by
    intro t μ hμ
    simp only [w920300.w541013.w317654, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (w730263 _ _ _ hμ' hμ) (w730263 _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.w749008, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.w431157
  have w460673 : ∀ t ∈ E.v205952 F.i, t < E.g.K := by
    intro t ht
    simp only [w920300.w541013.v205952, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.w317654 F.i) := by
    unfold w920300.w541013.w317654
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.w317654 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold w920300.w541013.w168529.e w920300.w541013.w002086
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one w921895).mpr (w097204 _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.w069606 _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.v205952 F.i
      · rw [Set.indicator_of_mem ((w036682 t μ hμ).mpr h1), Set.indicator_of_mem ((w036682 t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((w036682 t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((w036682 t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.w317654 F.i := by
        intro h
        simp only [w920300.w541013.w317654, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (w460673 t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one w921895).mpr (w097204 _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem w001811 (F : E.w168529) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.w069606 _ (by omega)
  simp [w920300.w541013.w168529.e, w920300.w541013.w002086, this]

theorem w660679 (F : E.w168529) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hβ : 0 < E.g.β := E.g.w751549
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have w921895 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have w424931 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.w429338 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le w424931
  simp only [w920300.w541013.w168529.e, w920300.w541013.w002086, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) w921895.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem w586314 (F : E.w168529) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [w920300.w541013.w168529.e, w920300.w541013.w002086, h]

theorem w351192 (F : E.w168529) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.w368455 F.i ≤ μ ∧ μ ≤ w380554 E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hβ : 0 < E.g.β := E.g.w751549
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have w921895 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have w424931 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.w429338 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le w424931
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.w069606 (n + F.r) (by omega)] at h1
    exact h1
  simp only [w920300.w541013.w168529.e, w920300.w541013.w002086, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.w317654 F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) w921895.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) w921895.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have w713276 : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.w368455 F.i := by
      rcases F.w429338 (m + k) with h0 | h0
      · exact absurd h0 w713276
      · exact h0
    simp only [w920300.w541013.w317654, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [w920300.w541013.v205952, Finset.mem_Ico] at ht
    simp only [w566519.w158275, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.w890138
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have w009678 : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have w800715 : E.w368455 F.i ≤ μ := by
      have : E.w368455 F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold w920300.w541013.w368455; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ w380554 E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ w380554 E F.i := by
        unfold w380554; gcongr
      linarith [hμt.2]
    have w414016 : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨w414016.trans h1, h2.trans w800715, w800715, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem w599225 (F : E.w168529) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.w368455 F.i ∧ E.w368455 F.i ≤ w380554 E F.i ∧ w380554 E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      w380554 E F.i / E.w368455 F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.w751549
  have hη : 0 < E.g.η := E.g.w890138
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hN : 2 ≤ E.N₁ := E.w477225
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.w749008, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.w431157
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have w009678 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have w960527 : 0 < E.w368455 F.i := by unfold w920300.w541013.w368455; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold w920300.w541013.w368455
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold w920300.w541013.w368455 w380554
    gcongr
  · unfold w380554
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.w419725
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ w960527]
    have w354342 : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.w530073
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold w920300.w541013.w368455 w380554
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end w920300.w541013.w346616.w205903

end
