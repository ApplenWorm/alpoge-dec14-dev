import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w802395

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def rep (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, zero_mem, not_true_eq_false, and_false,
      Set.setOf_false, Set.finite_empty]
  add_mem' := by
    intro r s hr hs
    refine (Set.Finite.union hr hs).subset ?_
    rintro W ⟨hW, h⟩
    by_contra h'
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
    exact h (add_mem (h'.1 hW) (h'.2 hW))
  smul_mem' := by
    intro c r hr
    refine Set.Finite.subset hr ?_
    rintro W ⟨hW, h⟩
    refine ⟨hW, fun h' => h ?_⟩
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) h'

def v950772 (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | ∀ W : ValuationSubring K, Over k W → r W ∈ W}
  zero_mem' := fun W _ => zero_mem W
  add_mem' := fun hr hs W hW => add_mem (hr W hW) (hs W hW)
  smul_mem' := fun c r hr W hW => by
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) (hr W hW)

def v930599 (k K : Type) [Field k] [Field K] [Algebra k K] : K →ₗ[k] ValuationSubring K → K :=
  LinearMap.pi fun _ => LinearMap.id

def null (k K : Type) [Field k] [Field K] [Algebra k K] : Submodule k (ValuationSubring K → K) :=
  v950772 k K ⊔ LinearMap.range (v930599 k K)

abbrev v208099 (k K : Type) [Field k] [Field K] [Algebra k K] : Type :=
  rep k K ⧸ (null k K).comap (rep k K).subtype

open Classical in
def w946033 (A : Subalgebra k K) : K →ₗ[k] ValuationSubring K → K where
  toFun f W := if (A : Set K) ⊆ W then f else 0
  map_add' f g := by
    funext W
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext W
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem w876313 {A : Subalgebra k K} {W : ValuationSubring K} (h : (A : Set K) ⊆ W) : Over k W :=
  fun c => h (A.algebraMap_mem c)

theorem v460377 {A B : Subalgebra k K} {W : ValuationSubring K} (hA : (A : Set K) ⊆ W)
    (hB : (B : Set K) ⊆ W) : ((A ⊔ B : Subalgebra k K) : Set K) ⊆ W := by
  let V : Subalgebra k K := { W.toSubring with algebraMap_mem' := w876313 hA }
  exact (sup_le (show A ≤ V from fun x hx => hA hx) (show B ≤ V from fun x hx => hB hx) :
    A ⊔ B ≤ V)

theorem v049065 (hO : w654132) {A : Subalgebra k K} (hA : w967832 A) (C : Subalgebra k K)
    (hAC : A ≤ C) (f : K) (h : ∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) : f ∈ C :=
  (hO K A.toSubring hA.w535623 hA.fraction).1 C.toSubring (fun _ hx => hAC hx) f h

theorem approx (hP : w710782) {A : Subalgebra k K} (hA : w967832 A)
    (r : ValuationSubring K → K) (hr : {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite) :
    ∃ f : K, ∀ W : ValuationSubring K, (A : Set K) ⊆ W → r W - f ∈ W := by
  classical
  let S := hr.toFinset.filter fun W : ValuationSubring K => (A : Set K) ⊆ W
  obtain ⟨f, h1, h2⟩ := hP K A.toSubring hA.w535623 hA.fraction S r 1
    (fun P hP => (Finset.mem_filter.mp hP).2)
  refine ⟨f, fun W hW => ?_⟩
  by_cases hS : W ∈ S
  · have := neg_mem (h1 W hS)
    rwa [one_mul, neg_sub] at this
  · have w076686 : r W ∈ W := by
      by_contra h
      exact hS (Finset.mem_filter.mpr ⟨hr.mem_toFinset.mpr ⟨w876313 hW, h⟩, hW⟩)
    exact sub_mem w076686 (h2 W hS hW)

theorem w543869 {r : ValuationSubring K → K} :
    r ∈ v950772 k K ↔ ∀ W : ValuationSubring K, Over k W → r W ∈ W :=
  Iff.rfl

theorem v028236 (f : K) (W : ValuationSubring K) : v930599 k K f W = f :=
  rfl

open Classical in
theorem w047822 (A : Subalgebra k K) (f : K) (W : ValuationSubring K) :
    w946033 A f W = if (A : Set K) ⊆ W then f else 0 :=
  rfl

theorem w959618 (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A : Subalgebra k K) (f : K) : w946033 A f ∈ rep k K := by
  refine Set.Finite.subset (hF f) ?_
  rintro W ⟨hW, h⟩
  refine ⟨hW, fun hf => h ?_⟩
  rw [w047822]
  split_ifs
  · exact hf
  · exact zero_mem W

theorem w438763 (hO : w654132) {A B : Subalgebra k K} (hc : v665085 A B) {f : K}
    (hf : f ∈ A ⊔ B) : w946033 A f ∈ null k K ↔ f ∈ A.toSubmodule ⊔ B.toSubmodule := by
  constructor
  · intro h
    obtain ⟨y, hy, z, ⟨g, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    have e1 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → y W + g = f := fun W w456188 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, v028236, w047822, if_pos w456188] at this
    have e2 : ∀ W : ValuationSubring K, ¬ (A : Set K) ⊆ W → y W + g = 0 := fun W w456188 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, v028236, w047822, if_neg w456188] at this
    have hfg : f - g ∈ A := v049065 hO hc.1 A le_rfl _ fun W w456188 => by
      rw [show f - g = y W by linear_combination -(e1 W w456188)]
      exact w543869.mp hy W (w876313 w456188)
    have hg : g ∈ B := v049065 hO hc.2.1 B le_rfl _ fun W w739831 => by
      by_cases w456188 : (A : Set K) ⊆ W
      · rw [show g = f - y W by linear_combination e1 W w456188]
        exact sub_mem (v460377 w456188 w739831 hf) (w543869.mp hy W (w876313 w456188))
      · rw [show g = -y W by linear_combination e2 W w456188]
        exact neg_mem (w543869.mp hy W (w876313 w739831))
    exact Submodule.mem_sup.mpr ⟨f - g, hfg, g, hg, sub_add_cancel f g⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨w946033 A (a + b) - v930599 k K b, ?_, v930599 k K b, ⟨b, rfl⟩,
      sub_add_cancel _ _⟩
    refine w543869.mpr fun W hW => ?_
    by_cases w456188 : (A : Set K) ⊆ W
    · rw [Pi.sub_apply, w047822, if_pos w456188, v028236, add_sub_cancel_right]
      exact w456188 ha
    · have w739831 := (hc.2.2 W hW).resolve_left w456188
      rw [Pi.sub_apply, w047822, if_neg w456188, v028236, zero_sub]
      exact neg_mem (w739831 hb)

theorem v831783 (hO : w654132) (hP : w710782)
    (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A B : Subalgebra k K) (hc : v665085 A B) : Nonempty (H A B ≃ₗ[k] v208099 k K) := by
  let φ : (A ⊔ B).toSubmodule →ₗ[k] v208099 k K :=
    ((null k K).comap (rep k K).subtype).mkQ ∘ₗ
      ((w946033 A).codRestrict (rep k K) (w959618 hF A)) ∘ₗ (A ⊔ B).toSubmodule.subtype
  have w441061 : LinearMap.ker φ =
      (A.toSubmodule ⊔ B.toSubmodule).submoduleOf (A ⊔ B).toSubmodule := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply]
    exact w438763 hO hc x.2
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f1, h1⟩ := approx hP hc.1 r hr
    have hr' : {W : ValuationSubring K | Over k W ∧ r W - f1 ∉ W}.Finite := by
      refine (Set.Finite.union hr (hF f1)).subset ?_
      rintro W ⟨hW, h⟩
      by_contra h'
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
      exact h (sub_mem (h'.1 hW) (h'.2 hW))
    obtain ⟨g, h2⟩ := approx hP hc.2.1 (fun W => r W - f1) hr'
    have hg : g ∈ A ⊔ B := v049065 hO hc.1 (A ⊔ B) le_sup_left g fun W hW => by
      have w456188 : (A : Set K) ⊆ W := fun x hx => hW (le_sup_left (a := A) (b := B) hx)
      have w739831 : (B : Set K) ⊆ W := fun x hx => hW (le_sup_right (a := A) (b := B) hx)
      rw [show g = (r W - f1) - (r W - f1 - g) by ring]
      exact sub_mem (h1 W w456188) (h2 W w739831)
    refine ⟨⟨-g, neg_mem hg⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, Submodule.coe_sub, LinearMap.codRestrict_apply]
    refine Submodule.mem_sup.mpr ⟨w946033 A (-g) - r + v930599 k K (f1 + g), ?_,
      v930599 k K (-(f1 + g)), ⟨_, rfl⟩,
      by rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]⟩
    refine w543869.mpr fun W hW => ?_
    by_cases w456188 : (A : Set K) ⊆ W
    · rw [Pi.add_apply, Pi.sub_apply, w047822, if_pos w456188, v028236,
        show -g - r W + (f1 + g) = -(r W - f1) by ring]
      exact neg_mem (h1 W w456188)
    · have w739831 := (hc.2.2 W hW).resolve_left w456188
      rw [Pi.add_apply, Pi.sub_apply, w047822, if_neg w456188, v028236,
        show (0 : K) - r W + (f1 + g) = -(r W - f1 - g) by ring]
      exact neg_mem (h2 W w739831)
  exact ⟨(Submodule.quotEquivOfEq _ _ w441061.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

end w802395

theorem w802395 : v731192 := by
  intro hO hP hPl k K _ _ _ _ hK A B A' B' hc hc'
  have hF := (hPl k K hK).1
  obtain ⟨e⟩ := w802395.v831783 hO hP hF A B hc
  obtain ⟨e'⟩ := w802395.v831783 hO hP hF A' B' hc'
  exact ⟨e.trans e'.symm⟩

end w439130.w285463
