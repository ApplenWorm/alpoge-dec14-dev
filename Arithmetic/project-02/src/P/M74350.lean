import P.M30414
import P.M57711

noncomputable section

namespace w439130.w893729.Val

open w902588 w633313
open scoped Classical

theorem w808417 : w526469 := by
  intro hC hO
  unfold w269124 w501129
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨w592256, -, -, hfin, w472461⟩ := hO k K X s b hb
  let F : k → Finset (w877358 k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ v288850 X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), X.v163401 y f) =
      ∑ P ∈ F c, X.v163401 P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.v163401 y f) (hfin c)
  have w079957 : ∀ i, w398963 X (b i) η = ∑ P ∈ F (b i), X.v163401 P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((w472461 P).2 _ hi).2.1).symm.trans ((w472461 P).2 _ hj).2.1))
  let U : Finset (w877358 k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.v163401 P f = ∑ i, ∑ P ∈ F (b i), X.v163401 P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have w890177 : ∀ P, P ∉ U → ∀ i, P ∉ v288850 X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := w354641 hC X η U fun P hP => w032015 X b hC hO hb hη P (w890177 P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => w079957 i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((w472461 P).2 _ h2).2.1).symm.trans ((w472461 P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := w354641 hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact w491335 X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (w890177 P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.v163401 P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => w840327 X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.v163401 P (η / (X.x - algebraMap k K c)) =
        w398963 X (b i) η / (b i - c) := by
      intro i
      rw [w079957 i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        w750087 X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have w573381 : (∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : w877358 k K => y.val η) (hfin c)
    have hneg : ∀ i, w398963 X (b i) η / (c - b i) = -(w398963 X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [w573381, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end w439130.w893729.Val
