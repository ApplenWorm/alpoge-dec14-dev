module
public import P.M17457
import P.M93406
import P.M87874

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w800428 (hn : n ∈ T.L Unit) (S : M.Sub ι) : v036057 b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (v556251.v027533 (T.w455080 Unit hn)) (T.w647272 _ _ (b.pure S).1.1)

theorem w534374 {T : v556251} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.w857491 t (T.w857491 s X) = T.w857491 s (T.w857491 t X) := by
  rw [← v556251.w571527 _ _ hX, ← v556251.w571527 _ _ hX, add_comm]

theorem w676252 {T : v556251} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (w425667 : n ≤ T.w857491 (-E) T.o) : n.pow ι ≤ T.w857491 (-E) (T.o.pow ι) := by
  have w189081 : T.o ∈ T.C Unit := T.w455080 Unit w357961.w421636.w691356
  rw [v556251.w943659 _ w189081]
  exact v747052.Sub.w671133 w425667

theorem w138908 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.w199037 S ≤ v036057 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (v747052.Sub.w671133 hon)) ?_
  have h := v556251.w884251 (show -E ≤ 0 by linarith) hB.1
  rwa [v556251.w033000 hB.1] at h

theorem w835174 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (v036057 b n E S) (b.w199037 S) ≠ ⊤ := by
  have h := w924590.w473026 _ (inf_le_right : v036057 b n E S ≤ T.w857491 (-E) (b.w199037 S)) (b.w199037 S)
  rw [w357961.w421636.w429051 (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem w126625 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    v036057 b n E S ⊓ T.w857491 t (n.pow ι) = T.w857491 t (v036057 b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.w199037 S ∈ T.C ι := hB.1
  have w735692 : n.pow ι ∈ T.C ι := v556251.v027533 (T.w455080 Unit hn)
  have w189081 : T.o.pow ι ∈ T.C ι := v556251.w909028
  have w550553 : T.w857491 (-E) (b.w199037 S) ∈ T.C ι := T.w647272 _ _ hBC
  have hnt : T.w857491 t (n.pow ι) ≤ T.w857491 (-E) (T.w857491 t (T.o.pow ι)) := by
    rw [← w534374 w189081]
    exact (v556251.w369498 t w735692 (T.w647272 _ _ w189081)).2 (w676252 w425667)
  have w167635 : T.w857491 (-E) (T.w857491 t (b.w199037 S)) = T.w857491 (-E) (b.w199037 S) ⊓ T.w857491 (-E) (T.w857491 t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, v556251.w328765 _ hBC (T.w647272 _ _ w189081)]
  have hmono : T.w857491 (-E) (T.w857491 t (b.w199037 S)) ≤ T.w857491 (-E) (b.w199037 S) :=
    (v556251.w369498 (-E) (T.w647272 _ _ hBC) hBC).2 (T.w181628 t ht _ hBC)
  rw [v036057, v556251.w328765 t w735692 w550553, w534374 hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [w167635]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.w181628 t ht _ w735692)) (inf_le_right.trans hmono)) inf_le_left

theorem w932980 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (v036057 b n E S) (T.w857491 t (n.pow ι)) = ENNReal.ofReal (t * w322504.w553964 S) := by
  have hB := (b.pure S).1
  have hBC : b.w199037 S ∈ T.C ι := hB.1
  have hX : v036057 b n E S ∈ T.C ι := w800428 b hn S
  have hBX : b.w199037 S ≤ v036057 b n E S := w138908 b hE hon S
  have hfin := w835174 b (n := n) (E := E) S
  have w178899 : T.w857491 t (v036057 b n E S) ≤ v036057 b n E S := T.w181628 t ht _ hX
  have hBt : T.w857491 t (b.w199037 S) ≤ b.w199037 S := T.w181628 t ht _ hBC
  have w327374 : T.w857491 t (b.w199037 S) ≤ T.w857491 t (v036057 b n E S) := (v556251.w369498 t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add w327374 w178899
  rw [v556251.w530617 t hX hBC, e1] at e2
  have w694113 : T.rel (v036057 b n E S) (T.w857491 t (n.pow ι)) = T.rel (v036057 b n E S) (T.w857491 t (v036057 b n E S)) := by
    apply w924590.v518576
    rw [w126625 b hE hn hon w425667 S ht, inf_eq_right.2 w178899]
  rw [w694113, ← (b.pure S).2, ← w357961.w421636.w604326 hB t]
  rw [add_comm (T.rel (v036057 b n E S) (T.w857491 t (v036057 b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem w371485 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (S : M.Sub ι) :
    T.rel (v036057 b n E S) (b.w199037 S) ≠ ⊤ ∧ T.w605439 (b.w199037 S) n = (T.rel (v036057 b n E S) (b.w199037 S)).toReal := by
  refine ⟨w835174 b S, ?_⟩
  rw [v556251.w519197 (b.pure S).1 hn w425667]
  exact w357961.w421636.w012649 (w138908 b hE hon S)

end w883580.Field.w682013
