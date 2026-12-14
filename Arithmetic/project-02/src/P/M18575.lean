import P.M86133
import P.M32220

noncomputable section

namespace w439130.w893729.v234420.w322952

open w902588 Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]

omit [w030724 k K] in
theorem w534089 (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def v288850 (X : Frame k K) (c : k) : Set (w877358 k K) := {y | y.v494659 1 (X.x - algebraMap k K c)}

theorem w467770 (hL : w325526) (X : Frame k K) (c : k) : (v288850 X c).Finite :=
  (hL.w907986 k K _ (w534089 X c)).subset fun P hP => by
    have h1 := (P.w428718 (w534089 X c)).mp hP
    show P.v121985 (X.x - algebraMap k K c) ≠ 0
    omega

omit [w030724 k K] in
theorem w961913 (X : Frame k K) (c : k) (ψ : w877358 k K → k) : w473002 X c ψ = ∑ᶠ y ∈ v288850 X c, ψ y := rfl

theorem w861464 (hL : w325526) (X : Frame k K) (c : k) (P : w877358 k K) :
    P ∈ v288850 X c ↔ P.v494659 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526 h⟩
    have h1 := hL.w252861 k K P 0 _ _ (P.w826404 (by norm_num) h) (P.w133803 hL.w041664 c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, w573381⟩
    have h1 := P.w086193 hL.w701526 h0
    rwa [w573381] at h1

variable {s : ℕ}

def v779970 (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def v382616 (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (w877358 k K) :=
  if v779970 b p ∈ Set.range b then ∅ else v288850 X (v779970 b p)

theorem w874829 (hL : w325526) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    w623496 X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), v382616 X b p := by
  ext P
  simp only [w623496, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, w573381⟩
    have hp : v779970 b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [v779970, w573381]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [v382616, hp ▸ hnr, ↓reduceIte]
    exact (w861464 hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [v382616] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, w573381⟩ := (w861464 hL X _ P).mp hp
      exact ⟨h0, w573381 ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [w573381]; rfl⟩

theorem w675934 (hL : w325526) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (w623496 X b L).Finite := by
  rw [w874829 hL]
  refine Set.finite_iUnion fun p => ?_
  rw [v382616]
  split_ifs
  · exact Set.finite_empty
  · exact w467770 hL X _

end One

section w329431

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [w030724 k₀ F₀]
  [∀ i, w030724 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, w877358 k₀ F₀ → w877358 k (F i)}

theorem w832143 (hL : w325526) (w941772 : w977758 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (w217862 : w238469 U φ Φ sp) (c : k₀) : ∀ᶠ i in U, v288850 (X i) (φ i c) = sp i '' v288850 X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with w388461
  have w029106 : f ≠ 0 := w534089 X₀ c
  have w512847 := hL.w907986 k₀ F₀ f w029106
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [w941772.hom.v121055 X₀.x (algebraMap k₀ F₀ c), hx, w941772.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : w877358 k₀ F₀ | P.v121985 f ≠ 0}, ((sp i P).v494659 1 (Φ i f) ↔ P.v494659 1 f) :=
    (eventually_all_finite w512847).mpr fun P _ => w217862.ge P 1 f
  filter_upwards [hf, h1, w217862.w069986 f, w941772.hom.v915263 w029106] with i hfi w645714 w018716 w713276
  ext Q
  simp only [v288850, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← w388461]
  constructor
  · intro hQ
    have w146387 := (Q.w428718 w713276).mp hQ
    obtain ⟨P, hP, rfl⟩ := w018716 Q (by omega)
    exact ⟨P, (w645714 P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.w428718 w029106).mp hP
    exact (w645714 P (show P.v121985 f ≠ 0 by omega)).mpr hP

omit [w030724 k₀ F₀] [∀ i, w030724 k (F i)] in
theorem w915429 (w217862 : w238469 U φ Φ sp) {S : Set (w877358 k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (w217862.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra w713276
  exact hi P hP P' hP' w713276 he

theorem w094374 (hL : w325526) (w941772 : w977758 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (w217862 : w238469 U φ Φ sp) (c : k₀) (w652736 : w877358 k₀ F₀ → k₀) (ψ : ∀ i, w877358 k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (w652736 P)) :
    ∀ᶠ i in U, w473002 (X i) (φ i c) (ψ i) = φ i (w473002 X₀ c w652736) := by
  have hS := w467770 hL X₀ c
  filter_upwards [w832143 hL w941772 hx w217862 c, w915429 w217862 hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, w941772.const.v078602 hS.toFinset w652736] with i h1 h2 h3 h4
  rw [w961913, w961913, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem w130728 (hL : w325526) (w941772 : w977758 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (w217862 : w238469 U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, w664351 (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (w664351 X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [w217862.val P f, w217862.val P (z 0), w217862.val P (z 1),
      w941772.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      w941772.const.mul (P.val f) (P.val (z 0) ^ J.2.1), w941772.const.pow (P.val (z 0)) J.2.1,
      w941772.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 w911673 h7
    rw [h4, h5, w911673, h7, h1, h2, h3]
  filter_upwards [w094374 hL w941772 hx w217862 (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, w941772.const.natCast J.1] with i h1 h2
  simp only [w664351]
  rw [← h2]
  exact h1

theorem w866579 (hL : w325526) (w941772 : w977758 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (w217862 : w238469 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, v382616 (X i) (fun j => φ i (b j)) p = sp i '' v382616 X₀ b p := by
  have ht : ∀ᶠ i in U, v779970 (fun j => φ i (b j)) p = φ i (v779970 b p) := by
    filter_upwards [w941772.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      w941772.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), w941772.const.v121055 (b p.2.1) (b p.1),
      w941772.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [v779970, v779970, h1, h2, h3, h4]
  by_cases hr : v779970 b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : v779970 (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : v779970 b p ∈ Set.range b := ⟨m, hm⟩
    simp only [v382616, h1, h2, ↓reduceIte, Set.image_empty]
  · have w713276 : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (v779970 b p) :=
      eventually_all.mpr fun m => w941772.const.v164908 fun h => hr ⟨m, h⟩
    filter_upwards [ht, w713276, w832143 hL w941772 hx w217862 (v779970 b p)] with i h1 h2 h3
    have h4 : v779970 (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [v382616, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem w990147 (hL : w325526) (w941772 : w977758 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (w217862 : w238469 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, w623496 (X i) (fun j => φ i (b j)) L = sp i '' w623496 X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => w866579 hL w941772 hx w217862 b (L := L) p] with i hi
  rw [w874829 hL, w874829 hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end w329431

end w439130.w893729.v234420.w322952

namespace w439130.w893729.v234420

open w902588 w322952

theorem w132927 : w147169 := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ w941772 X₀ X sp hx w217862
  exact ⟨fun c w652736 ψ hψ => w094374 hL w941772 hx w217862 c w652736 ψ hψ, fun z J f => w130728 hL w941772 hx w217862 z J f,
    fun s b L => ⟨w675934 hL X₀ b L, w990147 hL w941772 hx w217862 b L⟩⟩

end w439130.w893729.v234420
