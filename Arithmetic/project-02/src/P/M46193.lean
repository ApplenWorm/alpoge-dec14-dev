import P.M09808
import P.M32220

noncomputable section

namespace w439130.w902588.Pair.w776181

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

def w465360 (hL : w325526) (G : Finset (w877358 k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.v494659 0 f}
  add_mem' {a b} ha hb P hP := hL.w252861 k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.w058150 hL.w633397 (P.w133803 hL.w041664 c) (hf P hP)

theorem w452476 (hL : w325526) {G : Finset (w877358 k F)} {U : Submodule k F}
    (h : U ≤ w465360 hL G) : ∀ n : ℕ, U ^ n ≤ w465360 hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.w133803 hL.w041664 (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.w058150 hL.w633397 (w452476 hL h n ha P hP) (h hb P hP)

def w462765 (hL : w325526) {G : Finset (w877358 k F)} (M : Submodule k F) (hM : M ≤ w465360 hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.v854966 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526
      (P.1.w133803 hL.w041664 c) (hM f.2 P.1 P.2),
      P.1.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526]

theorem w427006 (hL : w325526) (P : w877358 k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.v494659 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.v494659 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (1 : k)
    · simpa using P.w133803 hL.w041664 (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526 h3 h2, h1]
    exact ⟨rfl, by simpa using P.w058150 hL.w633397 h3 h2⟩

theorem w644426 (hL : w325526) (X : Frame k F) {P : w877358 k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.v494659 0 f := by
  have h := (hL.w335429 k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def w546017 (S : Finset (w877358 k F)) : v211053 k F := ∑ P ∈ S, Finsupp.single P 1

omit [w030724 k F] in
open Classical in
theorem w412725 (S : Finset (w877358 k F)) (P : w877358 k F) :
    w546017 S P = if P ∈ S then 1 else 0 := by
  unfold w546017
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem w472143 (S : Finset (w877358 k F)) : (w546017 S).v957260 = S.card := by
  classical
  unfold w546017
  induction S using Finset.induction_on with
  | empty => simp [v211053.v957260]
  | insert a s ha ih =>
    have h1 : v211053.v957260 (Finsupp.single a (1 : ℤ) : v211053 k F) = 1 := by
      unfold v211053.v957260
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, v211053.w763942, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem w248392 (hL : w325526) (X : Frame k F) {S : Finset (w877358 k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ w169090 k ((2 : ℤ) • X.K - w546017 S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : w877358 k F, P.v494659 (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = w169090 k ((2 : ℤ) • X.K + 0) from rfl, hL.w335429 k F]
    simp
  rw [hR, hL.w335429 k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    w412725]
  constructor
  · intro h
    refine ⟨fun P => P.w826404 ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526
      rw [map_zero, sub_zero]
      exact P.w826404 (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.w086193 hL.w701526 (P.w826404 (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.w826404 (by norm_num) h1
    · simpa [hP] using h P

theorem w935678 (hL : w325526) (X : Frame k F) (S : Finset (w877358 k F))
    (hS : S.card + 2 < 2 * w236986 k F) :
    (finrank k (w169090 k ((2 : ℤ) • X.K - w546017 S)) : ℤ) = 3 * w236986 k F - 3 - S.card := by
  have w795580 : ((2 : ℤ) • X.K - w546017 S).v957260 = 2 * (2 * w236986 k F - 2) - S.card := by
    rw [v211053.w670036, v211053.w276862, hL.w350606 k F X, w472143]
  rw [hL.w556807 k F _ (by rw [w795580]; omega), w795580]
  ring

open Classical in
theorem w798897 (hL : w325526) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * w236986 k F ≤ finrank k U + c + 3)
    (B G : Finset (w877358 k F)) (w489823 : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * w236986 k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have w733795 : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = w169090 k ((2 : ℤ) • X.K - w546017 ∅) := by
    simp [Frame.R, w546017]
  have : FiniteDimensional k (X.R 2 0) := hL.w581873 k F _
  have : FiniteDimensional k (w169090 k ((2 : ℤ) • X.K - w546017 B)) := hL.w581873 k F _
  have : FiniteDimensional k (w169090 k ((2 : ℤ) • X.K - w546017 (B ∪ G))) := hL.w581873 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have w580807 : w169090 k ((2 : ℤ) • X.K - w546017 B) ≤ X.R 2 0 :=
    fun f hf => ((w248392 hL X w733795 f).mp hf).1
  have w412072 : U ⊓ w169090 k ((2 : ℤ) • X.K - w546017 B) ≤ w465360 hL G :=
    fun f hf P hP => w644426 hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := w462765 hL _ w412072
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have w441061 : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ w169090 k ((2 : ℤ) • X.K - w546017 (B ∪ G)) := by
      intro v
      have hv1 := (w248392 hL X w733795 v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (w248392 hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with w982678 | hPG
      · exact hv1.2 P w982678
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] w169090 k ((2 : ℤ) • X.K - w546017 (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) w441061
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have w694113 := Submodule.finrank_sup_add_finrank_inf_eq U (w169090 k ((2 : ℤ) • X.K - w546017 B))
    have w033666 : finrank k ↥(U ⊔ w169090 k ((2 : ℤ) • X.K - w546017 B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU w580807)
    have w085608 := w935678 hL X ∅ (by simp; omega)
    have f1 := w935678 hL X B (by omega)
    have f2 := w935678 hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint w489823]; omega)
    rw [← hR] at w085608
    rw [Finset.card_union_of_disjoint w489823] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at w085608
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((w248392 hL X w733795 v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem w426573 {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end w439130.w902588.Pair.w776181
