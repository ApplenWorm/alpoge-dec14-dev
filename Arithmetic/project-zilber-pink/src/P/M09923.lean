import P.M78800
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

theorem w247619 {p : Type} [Fintype p] (W : Submodule ℚ (p → ℚ)) (x : p → ℚ) (hx : x ∉ W) :
    ∃ c : p → ℤ, ∑ i, (c i : ℚ) * x i ≠ 0 ∧ ∀ z ∈ W, ∑ i, (c i : ℚ) * z i = 0 := by
  classical
  obtain ⟨f, hf, hW⟩ := W.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun i => f fun j => if i = j then 1 else 0)
  choose c hc using hb
  have e : ∀ z : p → ℚ, ∑ i, (c i : ℚ) * z i = (b : ℤ) * f z := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ f z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc i
    simp only [eq_intCast, zsmul_eq_mul] at this
    rw [this, smul_eq_mul]
    ring
  refine ⟨c, ?_, fun z hz => ?_⟩
  · rw [e]
    exact mul_ne_zero (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)) hf
  · have : f z ∈ W.map f := Submodule.mem_map_of_mem hz
    rw [hW] at this
    rw [e, (Submodule.mem_bot ℚ).1 this, mul_zero]

theorem w957227 (k K n : ℕ) (hk : k ≤ K) :
    (((Finset.range k).powerset).filter fun s => s.card ≤ n).card ≤ (K + 1) ^ n := by
  have h1 : (((Finset.range k).powerset).filter fun s => s.card ≤ n) ⊆
      (Finset.range (n + 1)).biUnion fun i => (Finset.range k).powersetCard i := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨s.card, by omega, hs.1, rfl⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.card_powersetCard, Finset.card_range, one_pow, mul_one]
  have h2 : 0 < n.choose i := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hi)
  exact ((Nat.choose_le_pow k i).trans (Nat.pow_le_pow_left hk i)).trans (Nat.le_mul_of_pos_right _ h2)

theorem w212889 (w560378 : w625045) (w403806 : w728931) {G p ι : Type} [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G)
    (hA : Submonoid.closure A = ⊤) (hy : w619806 y) (𝒮 : Finset ι) (W : ι → Submodule ℚ (p → ℚ)) (m : ℕ)
    (hm : 𝒮.card ≤ m) : ∃ γ, v968609 A ((m + 1) ^ Fintype.card p) γ ∧
      ∀ s ∈ 𝒮, (∀ δ, w729349 (y δ) ∈ W s) ∨ w729349 (y γ) ∉ W s := by
  classical
  have h1 : ∀ s, ∃ c : p → ℤ, (∀ δ, w729349 (y δ) ∈ W s) ∨
      ((∃ δ, ∑ i, (c i : ℚ) * w729349 (y δ) i ≠ 0) ∧ ∀ z ∈ W s, ∑ i, (c i : ℚ) * z i = 0) := by
    intro s
    by_cases h : ∀ δ, w729349 (y δ) ∈ W s
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨δ, hδ⟩ := not_forall.1 h
      obtain ⟨c, h1, h2⟩ := w247619 _ _ hδ
      exact ⟨c, Or.inr ⟨⟨δ, h1⟩, h2⟩⟩
  choose c hc using h1
  let T := 𝒮.filter fun s => ¬ ∀ δ, w729349 (y δ) ∈ W s
  let φ : ι → (p → ℤ) →+ ℤ := fun s => AddMonoidHom.mk' (fun z => c s ⬝ᵥ z) (dotProduct_add _)
  have hφ : ∀ s z, ((φ s z : ℤ) : ℚ) = ∑ i, (c s i : ℚ) * w729349 z i := fun s z => by simp [φ, dotProduct, w729349]
  obtain ⟨γ₀, h₀⟩ := w403806 G _ y (T.image φ) hy (by
    intro ψ hψ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨δ, hδ⟩ := ((hc s).resolve_left (Finset.mem_filter.1 hs).2).1
    exact ⟨δ, fun h => hδ (by rw [← hφ, h, Int.cast_zero])⟩)
  let P : MvPolynomial p ℚ := ∏ s ∈ T, ∑ i, MvPolynomial.C (c s i : ℚ) * MvPolynomial.X i
  have hP : ∀ z, eval z P = ∏ s ∈ T, ∑ i, (c s i : ℚ) * z i := fun z => by simp [P]
  have hd : P.totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s _ => ?_).trans ?_
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simpa using (Finset.card_filter_le _ _).trans hm
  obtain ⟨γ, hw, hγ⟩ := w560378 G p y A m P hA hy hd ⟨γ₀, by
    rw [hP]
    refine Finset.prod_ne_zero_iff.2 fun s hs => ?_
    rw [← hφ]
    exact Int.cast_ne_zero.2 (h₀ _ (Finset.mem_image_of_mem _ hs))⟩
  refine ⟨γ, hw, fun s hs => ?_⟩
  by_cases h : ∀ δ, w729349 (y δ) ∈ W s
  · exact Or.inl h
  · rw [hP] at hγ
    exact Or.inr fun hz => Finset.prod_ne_zero_iff.1 hγ s (Finset.mem_filter.2 ⟨hs, h⟩)
      (((hc s).resolve_left h).2 _ hz)

theorem v585129 : w218760 := by
  classical
  intro w560378 w403806 G p _ _ y A K hA hy
  let w467740 : (ℕ → G) → Finset ℕ → Submodule ℚ (p → ℚ) := fun w s => Submodule.span ℚ ((fun j => w729349 (y (w j))) '' s)
  have mono : ∀ w s t, s ⊆ t → w467740 w s ≤ w467740 w t := fun w s t h => Submodule.span_mono (Set.image_mono h)
  have main : ∀ k ≤ K, ∃ w : ℕ → G, (∀ j, v968609 A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧
      ∀ s ⊆ Finset.range k, s.card ≤ Fintype.card p →
        (∀ δ, w729349 (y δ) ∈ w467740 w s) ∨ s.card ≤ Module.finrank ℚ (w467740 w s) := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun _ => 1, fun _ => w891807 _ _, fun s hs _ => Or.inr ?_⟩
      have : s = ∅ := by simpa using hs
      simp [this]
    | succ k ih =>
      intro hk
      obtain ⟨w, hw, hs⟩ := ih (by omega)
      obtain ⟨γ, hγ, h⟩ := w212889 w560378 w403806 y A hA hy _ (w467740 w) _ (w957227 k K (Fintype.card p) (by omega))
      have cg : ∀ s : Finset ℕ, k ∉ s → w467740 (Function.update w k γ) s = w467740 w s := by
        intro s w099518
        refine congrArg (Submodule.span ℚ) (Set.image_congr fun j hj => ?_)
        have w713276 : j ≠ k := fun e => w099518 (by rw [← e]; exact hj)
        simp only [Function.update_of_ne w713276]
      refine ⟨Function.update w k γ, fun j => ?_, fun s hsk hc => ?_⟩
      · by_cases e : j = k
        · rw [e, Function.update_self]; exact hγ
        · rw [Function.update_of_ne e]; exact hw j
      have h0 : s.erase k ⊆ Finset.range k := by
        intro j hj
        have h1 := Finset.mem_erase.1 hj
        have h2 := Finset.mem_range.1 (hsk h1.2)
        exact Finset.mem_range.2 (by omega)
      have hc0 : (s.erase k).card ≤ Fintype.card p := Finset.card_erase_le.trans hc
      have hle : w467740 w (s.erase k) ≤ w467740 (Function.update w k γ) s :=
        (cg _ (Finset.notMem_erase k s)).ge.trans (mono _ _ _ (Finset.erase_subset k s))
      by_cases hf : ∀ δ, w729349 (y δ) ∈ w467740 w (s.erase k)
      · exact Or.inl fun δ => hle (hf δ)
      have h1 := (hs _ h0 hc0).resolve_left hf
      right
      by_cases w099518 : k ∈ s
      · have h2 := (h _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h0, hc0⟩)).resolve_left hf
        have h3 : w729349 (y γ) ∈ w467740 (Function.update w k γ) s :=
          Submodule.subset_span ⟨k, w099518, by simp only [Function.update_self]⟩
        have h4 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e => h2 (e.ge h3))
        have h5 := Finset.card_erase_of_mem w099518
        omega
      · rw [Finset.erase_eq_of_notMem w099518] at h1
        rwa [cg s w099518]
  obtain ⟨w, hw, hs⟩ := main K le_rfl
  refine ⟨fun j => w j, fun j => hw j, fun s hc γ => ?_⟩
  obtain ⟨t, w082701, ht⟩ := Finset.exists_subset_card_eq hc
  have hcard : (t.map Fin.valEmbedding).card = Fintype.card p := by rw [Finset.card_map, ht]
  have hle : w467740 w (t.map Fin.valEmbedding) ≤ Submodule.span ℚ ((fun j : Fin K => w729349 (y (w j))) '' s) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i, w082701 hi, rfl⟩
  apply hle
  rcases hs (t.map Fin.valEmbedding) (fun j hj => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
    exact Finset.mem_range.2 i.2) hcard.le with h | h
  · exact h γ
  · have : w467740 w (t.map Fin.valEmbedding) = ⊤ :=
      Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top, Module.finrank_fintype_fun_eq_card, ← hcard]; exact h)
    rw [this]
    trivial

end w810138.w527224
