import P.M09808
import P.M88000
import P.M46193

noncomputable section

namespace w439130.w902588.Pair

open Module

namespace w776181

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w468152 (hL : w325526) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (Γ : Finset (w877358 k F)) (hU : U ≤ X.R 2 0) (hc : 3 * w236986 k F ≤ finrank k U + c + 3)
    (hg : 100 ≤ w236986 k F) (hΓ : Γ.card ≤ 4 * w236986 k F) (hK : ∀ P ∈ Γ, X.K P = 0) :
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W,
      (∀ P ∈ Γ, P.v494659 0 w) ∧ ((∀ P ∈ Γ, P.v494659 1 w) → w = 0) := by
  classical
  have : Infinite k := by
    have := (inferInstance : w030724 k F).w026728
    infer_instance
  have hreg : U ≤ w465360 hL Γ := fun f hf P hP => w644426 hL X (hK P hP) (hU hf)
  have w497603 : ∀ (P : w877358 k F) {a b : F}, P.v494659 0 a → P.v494659 0 b →
      P.val (a * b) = P.val a * P.val b :=
    fun P _ _ ha hb => P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526 ha hb
  obtain ⟨part, w998640⟩ := w970788 ↥Γ
  let A : Fin 5 → Finset (w877358 k F) := fun i =>
    (Finset.univ.filter fun x : ↥Γ => part x = i).map (Function.Embedding.subtype _)
  have w782580 : ∀ i, (A i).card = (Finset.univ.filter fun x : ↥Γ => part x = i).card :=
    fun i => Finset.card_map _
  have w705018 : ∀ i (x : ↥Γ), x.1 ∈ A i ↔ part x = i := by
    intro i x
    simp [A]
  have w196644 : ∀ i, ∀ P ∈ A i, P ∈ Γ := by
    intro i P hP
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hP
    obtain ⟨x, -, rfl⟩ := hP
    exact x.2
  have w188221 : ∀ i, (A i).card ≤ 4 * w236986 k F / 5 + 1 := by
    intro i
    have := w998640 i
    rw [Fintype.card_coe] at this
    rw [w782580]
    omega
  have w493661 : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hPi w855329
    have hP := w196644 i P hPi
    exact hij (((w705018 i ⟨P, hP⟩).mp hPi).symm.trans ((w705018 j ⟨P, hP⟩).mp w855329))
  have hu : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ U, (∀ P ∈ A j, P.val u = 0) ∧
      ((A i).filter fun P => P.val u = 0).card ≤ c := by
    intro i j hij
    obtain ⟨Y, hY, w388665⟩ := w798897 hL X U c hU hc (A j) (A i) (w493661 j i (Ne.symm hij))
      (fun P hP => hK P (by rcases Finset.mem_union.mp hP with h | h <;> exact w196644 _ P h))
      (by have := w188221 i; have := w188221 j; omega)
    obtain ⟨y, hy, hy0⟩ := w777198 Y c (by rw [Fintype.card_coe]; exact hY)
    obtain ⟨u, w459517, hu0, w003997⟩ := w388665 y hy
    refine ⟨u, w459517, hu0, ?_⟩
    simp_rw [w003997] at hy0
    rwa [w426573 (A i) (fun P => P.val u = 0)] at hy0
  choose! u w459517 hu0 hucard using hu
  have h4 : ∀ i : Fin 5, (Finset.univ.erase i).card = 4 := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  let m : Fin 5 → F := fun i => ∏ j ∈ Finset.univ.erase i, u i j
  have w270306 : ∀ i, m i ∈ U ^ 4 := by
    intro i
    have key : ∀ s : Finset (Fin 5), s ⊆ Finset.univ.erase i → ∏ j ∈ s, u i j ∈ U ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.prod_empty, Finset.card_empty, pow_zero]
        exact Submodule.one_le.mp le_rfl
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Submodule.mul_mem_mul
          (w459517 i a (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self a s))).symm)
          (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
    simpa [h4 i] using key _ (Finset.Subset.refl _)
  have w598144 : ∀ i, m i ∈ w465360 hL Γ := fun i => w452476 hL hreg 4 (w270306 i)
  have w051432 : ∀ i, ∀ P ∈ Γ, P.val (m i) = ∏ j ∈ Finset.univ.erase i, P.val (u i j) :=
    fun i P hP => (w427006 hL P _ _ fun j hj =>
      hreg (w459517 i j (Finset.ne_of_mem_erase hj).symm) P hP).1
  let Z : Fin 5 → Finset (w877358 k F) := fun i => (A i).filter fun P => P.val (m i) = 0
  have w512847 : ∀ i, (Z i).card ≤ 4 * c := by
    intro i
    have hsub : Z i ⊆ (Finset.univ.erase i).biUnion
        fun j => (A i).filter fun P => P.val (u i j) = 0 := by
      intro P hP
      obtain ⟨w239323, h0⟩ := Finset.mem_filter.mp hP
      rw [w051432 i P (w196644 i P w239323)] at h0
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨w239323, hj0⟩⟩
    calc (Z i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, ((A i).filter fun P => P.val (u i j) = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c :=
        Finset.sum_le_sum fun j hj => hucard i j (Finset.ne_of_mem_erase hj).symm
      _ = 4 * c := by rw [Finset.sum_const, h4 i, smul_eq_mul]
  have hY : ∀ i, ∃ Y : Submodule k (↥(A i \ Z i) → k), (A i \ Z i).card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ v ∈ U, (∀ P ∈ (∅ : Finset (w877358 k F)), P.val v = 0) ∧
        ∀ P : ↥(A i \ Z i), y P = P.1.val v := fun i =>
    w798897 hL X U c hU hc ∅ (A i \ Z i) (Finset.disjoint_empty_left _)
      (fun P hP => by
        rw [Finset.empty_union] at hP
        exact hK P (w196644 i P (Finset.mem_sdiff.mp hP).1))
      (by
        have := w188221 i
        have := Finset.card_le_card (Finset.sdiff_subset (s := A i) (t := Z i))
        simp only [Finset.card_empty]
        omega)
  choose Y w776505 w388665 using hY
  have h5 : U ^ 5 ≤ w465360 hL Γ := w452476 hL hreg 5
  let φ := w462765 hL (U ^ 5) h5
  have hmul : ∀ i, ∀ v ∈ U, v * m i ∈ U ^ 5 := fun i v w573381 => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ']
    exact Submodule.mul_mem_mul w573381 (w270306 i)
  let T : Fin 5 → Submodule k (↥Γ → k) := fun i =>
    Submodule.span k {f | ∃ v ∈ U, f = fun x : ↥Γ => x.1.val (v * m i)}
  have w082438 : ∀ i, T i ≤ LinearMap.range φ := by
    intro i
    rw [Submodule.span_le]
    rintro f ⟨v, w573381, rfl⟩
    exact ⟨⟨v * m i, hmul i v w573381⟩, rfl⟩
  have hT : ∀ i, ∀ f ∈ T i, ∀ x : ↥Γ, part x ≠ i → f x = 0 := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, w573381, rfl⟩ := hf
      intro x hx
      have hxA : x.1 ∈ A (part x) := (w705018 _ x).mpr rfl
      change x.1.val (v * m i) = 0
      rw [w497603 x.1 (hreg w573381 x.1 x.2) (w598144 i x.1 x.2), w051432 i x.1 x.2,
        Finset.prod_eq_zero (i := part x) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
          (hu0 i (part x) (Ne.symm hx) x.1 hxA), mul_zero]
    | zero => intro x _; rfl
    | add f g _ _ hf hg => intro x hx; simp [hf x hx, hg x hx]
    | smul a f _ hf => intro x hx; simp [hf x hx]
  have hcard : ∀ i, (Finset.univ.filter fun x : ↥Γ => part x = i).card ≤
      finrank k (T i) + 5 * c := by
    intro i
    rw [← w782580]
    have w564985 : ∀ x : ↥(A i \ Z i), x.1 ∈ Γ := fun x => w196644 i x.1 (Finset.mem_sdiff.mp x.2).1
    let ψ : (↥Γ → k) →ₗ[k] (↥(A i \ Z i) → k) :=
      LinearMap.pi fun x => (x.1.val (m i))⁻¹ • LinearMap.proj ⟨x.1, w564985 x⟩
    have w492727 : Y i ≤ (T i).map ψ := by
      intro y hy
      obtain ⟨v, w573381, -, hyv⟩ := w388665 i y hy
      refine ⟨fun x : ↥Γ => x.1.val (v * m i), Submodule.subset_span ⟨v, w573381, rfl⟩, ?_⟩
      funext x
      have hm0 : x.1.val (m i) ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, h⟩)
      simp only [ψ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hyv x, w497603 x.1 (hreg w573381 x.1 (w564985 x)) (w598144 i x.1 (w564985 x))]
      field_simp
    have e1 : finrank k (Y i) ≤ finrank k ((T i).map ψ) := Submodule.finrank_mono w492727
    have e2 := Submodule.finrank_map_le ψ (T i)
    have w694113 := w776505 i
    have w033666 : (A i \ Z i).card + (Z i).card = (A i).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have w574061 := w512847 i
    omega
  have hQ := w553848 part (LinearMap.range φ) T c w082438 hT hcard
  rw [Fintype.card_coe] at hQ
  obtain ⟨W₀, w783065⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hinj : Function.Injective (φ.domRestrict W₀) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v w573381 => ?_)
    have hmem : (v : ↥(U ^ 5)) ∈ LinearMap.ker φ ⊓ W₀ := ⟨w573381, v.2⟩
    rw [w783065.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hrange : LinearMap.range (φ.domRestrict W₀) = LinearMap.range φ := by
    rw [LinearMap.range_domRestrict]
    refine le_antisymm (LinearMap.map_le_range) ?_
    rintro y ⟨v, rfl⟩
    have w573381 : v ∈ LinearMap.ker φ ⊔ W₀ := by rw [w783065.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp w573381
    exact ⟨b, hb, by rw [map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
  let e := LinearEquiv.ofInjective _ hinj
  have : Module.Finite k W₀ := Module.Finite.equiv e.symm
  refine ⟨W₀.map (U ^ 5).subtype, Submodule.map_subtype_le _ _, inferInstance, ?_, ?_⟩
  · have e1 := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W₀).finrank_eq
    have e2 := e.finrank_eq
    rw [hrange] at e2
    omega
  · rintro w ⟨v, w573381, rfl⟩
    refine ⟨fun P hP => h5 v.2 P hP, fun h1 => ?_⟩
    have hφ : φ v = 0 := by
      funext x
      change x.1.val v.1 = 0
      apply x.1.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526
      rw [map_zero, sub_zero]
      exact h1 x.1 x.2
    have hmem : v ∈ LinearMap.ker φ ⊓ W₀ := ⟨hφ, w573381⟩
    rw [w783065.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]

end w776181

theorem w689234 : w219584 := fun hL _ _ _ _ _ _ X U c Γ => w776181.w468152 hL X U c Γ

end w439130.w902588.Pair
