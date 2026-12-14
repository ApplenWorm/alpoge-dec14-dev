module
public import P.M12628
public import P.M97063
import P.M80717

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961

theorem w560912.w933996 {L : Type*} [w694147 L] (y y' : w560912 L) :
    (y ⊔ y').v463997 + (y ⊓ y').v463997 = y.v463997 + y'.v463997 := by
  simp only [w560912.w740753, ← integral_add (w560912.w038903 _) (w560912.w038903 _)]
  congr 1; funext a; have := w919496.w391512 (y.step a) (y'.step a); simp only [w560912.w028727, w560912.w342281]; linarith

theorem w560912.w898363 {L : Type*} [w694147 L] (y y' : w560912 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [w560912.w342281, w560912.w028727, w560912.w767154]; split_ifs <;> simp

namespace v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem w171192.v633342 {s : Set (T.Sub ι)} (h : T.w171192 s S) (h' : T.w171192 s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem w384816 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.tow738040.w907786 (S ⊔ S') + T.tow738040.w907786 (S ⊓ S') = T.tow738040.w907786 S + T.tow738040.w907786 S' :=
  T.tow738040.w384816 ⟨S, hS⟩ ⟨S', hS'⟩

private theorem w465006 (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.w171192 s S) :
    T.w171192 ((fun A => T.w857491 t A) '' s) (T.w857491 t S) := by
  refine ⟨T.w647272 t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (w369498 t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.w647272 (-t) B hB
    have e : T.w857491 t (T.w857491 (-t) B) = B := by rw [← w571527 _ _ hB, add_neg_cancel, w033000 hB]
    rw [← e, w369498 t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (w369498 t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem w140841 : T.o ∈ T.C Unit := by simpa only [w972527] using (w909028 : T.o.pow Unit ∈ T.C Unit)
private theorem w691356 : T.o ∈ T.L Unit := by simpa only [w972527] using T.w217317 Unit
private theorem w464316 : T.tow738040.w907786 T.o = 0 := by simpa only [w972527] using T.tow738040.w464316 Unit

end v556251

namespace w530795
variable {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T)

private theorem w479518 (S : M.Sub Unit) : b.w199037 S ∈ T.C Unit := (b.pure S).1.1
private theorem w347604 (S : M.Sub Unit) : b.w199037 S ≤ T.o := (b.pure S).1.2.1.trans_eq (v556251.w972527 _)

def w945424 (y : M.F) (n : T.Sub Unit) : Prop := T.w171192 (Set.range fun β => T.w857491 (-β) (b.w199037 (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem w945424.le (h : b.w945424 y n) (β : ℝ) : T.w857491 (-β) (b.w199037 (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem w945424.w818011 (h : b.w945424 y n) : b.w199037 (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, v556251.w033000 (b.w479518 _)] at this

theorem w945424.mono (h : b.w945424 y n) (h' : b.w945424 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((v556251.w369498 _ (b.w479518 _) (b.w479518 _)).2 (b.w199037.mono (le β))).trans (h'.le β)

theorem w945424.v933416 (h : b.w945424 y n) (c : ℝ) : b.w945424 (y.v933416 c) (T.w857491 (-c) n) := by
  unfold w945424
  convert v556251.w465006 (-c) (by rintro _ ⟨β, rfl⟩; exact T.w647272 _ _ (b.w479518 _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.w857491 (-(β + c)) (b.w199037 (y.step (β + c - c))) = T.w857491 (-c) (T.w857491 (-β) (b.w199037 (y.step β)))
  rw [add_sub_cancel_right, ← v556251.w571527 _ _ (b.w479518 _), neg_add_rev]

variable (hm : M.v296260 = 1)
include hm

variable (b) in
theorem w177293 (y : M.F) : ∃ n ∈ T.L Unit, b.w945424 y n ∧ T.tow738040.w907786 n = y.v463997 := by
  have f : (fun β => T.v857391 (b.w199037 (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then w357961.v296260 (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← w322504.w230914, w322504.w948958, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, w573381⟩ := v556251.w817543 (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.w199037.mono (y.anti h)) (by rw [f]; exact y.w038903)
  exact ⟨n, hn, hj, by rw [w573381, f, ← w560912.w740753]⟩

theorem w326057 : b.w945424 0 T.o := by
  obtain ⟨n, hn, hj, w573381⟩ := w177293 b hm 0
  have := hj.w818011
  simp [w560912.w767154, b.w557385 hm, v556251.w972527] at this
  rwa [v556251.w507113 v556251.w691356 hn this (by rw [w573381, w560912.w745794, v556251.w464316])]

theorem w945424.v509008 (h : b.w945424 y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := w177293 b hm y; rwa [v556251.w171192.v633342 h h']

theorem w945424.w907786 (h : b.w945424 y n) : T.tow738040.w907786 n = y.v463997 := by
  obtain ⟨n', -, h', w573381⟩ := w177293 b hm y; rwa [v556251.w171192.v633342 h h']

theorem w945424.w602165 (h : b.w945424 y n) : b.w945424 (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.w857491 (-β) (b.w199037 ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.w857491 (-β) T.o else T.w857491 (-β) (b.w199037 (y.step β)) := fun β => by
    rw [w560912.w028727, w560912.w767154]; split_ifs <;> simp [b.w557385 hm, v556251.w972527]
  refine ⟨(T.C Unit).sup_mem h.1 v556251.w140841, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.w181628 _ (by linarith) _ v556251.w140841).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((v556251.w369498 _ (b.w479518 _) v556251.w140841).2 (b.w347604 _)).trans this, this]
  · simpa [v556251.w033000 v556251.w140841] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem w945424.w169704 (h : b.w945424 y n) : T.tow738040.w907786 (n ⊓ T.o) = (y ⊓ 0).v463997 := by
  have e := v556251.w384816 (h.v509008 hm) v556251.w691356
  have := w560912.w933996 y 0
  rw [(h.w602165 hm).w907786 hm, h.w907786 hm, v556251.w464316] at e; rw [w560912.w745794] at this; linarith

theorem w945424.v467638 (h : b.w945424 y n) (h' : b.w945424 y' n') (e : (y ⊔ y').v463997 ≤ T.tow738040.w907786 (n ⊔ n')) :
    b.w945424 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, w874352, hj, w573381⟩ := w177293 b hm (y ⊓ y')
  have mod := v556251.w384816 (h.v509008 hm) (h'.v509008 hm)
  have := w560912.w933996 y y'
  rw [h.w907786 hm, h'.w907786 hm] at mod
  rwa [← v556251.w507113 w874352 ((T.L Unit).inf_mem (h.v509008 hm) (h'.v509008 hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [w573381]; linarith)]

theorem w945424.w323494 (h : b.w945424 y n) (h' : b.w945424 y' n')
    (e : (y ⊔ y').v463997 ≤ T.tow738040.w907786 (n ⊔ n')) : b.w199037 (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := w177293 b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx v556251.w691356
  have m1 := v556251.w384816 (ho (h.v509008 hm)) (ho (h'.v509008 hm))
  rw [inf_inf_inf_comm, inf_idem, (h.v467638 hm h' e).w169704 hm, h.w169704 hm, h'.w169704 hm] at m1
  have w066881 := w560912.w933996 (y ⊓ 0) (y' ⊓ 0)
  rw [← w560912.w898363, inf_inf_inf_comm, inf_idem] at w066881
  rw [v556251.w507113 ((T.L Unit).sup_mem (ho (h.v509008 hm)) (ho (h'.v509008 hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.w169704 hm]; linarith), ← w560912.w028727]
  exact le_inf hj.w818011 (b.w347604 _)
end w530795

end w357961
