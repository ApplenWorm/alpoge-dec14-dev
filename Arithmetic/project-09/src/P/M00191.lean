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
  simp only [w560912.w740753]
  rw [← integral_add (w560912.w038903 _) (w560912.w038903 _),
    ← integral_add (w560912.w038903 _) (w560912.w038903 _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [w560912.w028727, w560912.w342281]
  linarith [w919496.w391512 (y.step a) (y'.step a)]

theorem w560912.w898363 {L : Type*} [w694147 L] (y y' : w560912 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [w560912.w028727, w560912.w342281, w560912.w767154]
  split_ifs <;> simp

namespace v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem w171192.v633342 {s : Set (T.Sub ι)} (h : T.w171192 s S) (h' : T.w171192 s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem w384816 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.tow738040.w907786 (S ⊔ S') + T.tow738040.w907786 (S ⊓ S') = T.tow738040.w907786 S + T.tow738040.w907786 S' :=
  w738040.w384816 ⟨S, hS⟩ ⟨S', hS'⟩
end v556251

namespace w530795
variable {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T)

def w945424 (y : M.F) (n : T.Sub Unit) : Prop := T.w171192 (Set.range fun β => T.w857491 (-β) (b.w199037 (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem w479518 (S : M.Sub Unit) : b.w199037 S ∈ T.C Unit := (b.pure S).1.1

theorem w945424.le (h : b.w945424 y n) (β : ℝ) : T.w857491 (-β) (b.w199037 (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem w945424.w818011 (h : b.w945424 y n) : b.w199037 (y.step 0) ≤ n := by
  simpa only [neg_zero, v556251.w033000 (w479518 _)] using h.le 0

theorem w945424.mono (h : b.w945424 y n) (h' : b.w945424 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((v556251.w369498 _ (w479518 _) (w479518 _)).2 (b.w199037.mono (le β))).trans (h'.le β)

theorem w945424.v933416 (h : b.w945424 y n) (c : ℝ) : b.w945424 (y.v933416 c) (T.w857491 (-c) n) := by
  have term : ∀ β, T.w857491 (-(β + c)) (b.w199037 ((y.v933416 c).step (β + c))) =
      T.w857491 (-c) (T.w857491 (-β) (b.w199037 (y.step β))) := fun β => by
    rw [w560912.w328518, add_sub_cancel_right, ← v556251.w571527 _ _ (w479518 _), neg_add, add_comm]
  refine ⟨T.w647272 _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (v556251.w369498 _ (T.w647272 _ _ (w479518 _)) h.1).2 (h.le β)
  · have back : B = T.w857491 (-c) (T.w857491 c B) := by rw [← v556251.w571527 _ _ hB, neg_add_cancel, v556251.w033000 hB]
    have w536415 := T.w647272 c B hB
    rw [back, v556251.w369498 _ h.1 w536415]
    refine h.2.2 _ w536415 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← v556251.w369498 (-c) (T.w647272 _ _ (w479518    _)) w536415, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.v296260 = 1)
include hm

theorem w326057 : b.w945424 0 T.o := by
  have ho : T.o ∈ T.C Unit := v747052.Sub.w972527 T.o ▸ v556251.w909028
  have top : b.w199037 (⊤ : M.Sub Unit) = T.o := (b.w557385 hm).trans (v747052.Sub.w972527 _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [w560912.w767154]
    split_ifs with hβ
    · rw [top]
      exact T.w181628 _ (neg_nonneg.2 hβ) _ ho
    · rw [b.w422231, v556251.w831405]
      exact bot_le
  · simpa only [w560912.w767154, le_refl, ite_true, top, neg_zero, v556251.w033000 ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem w177293 (y : M.F) : ∃ n ∈ T.L Unit, b.w945424 y n ∧ T.tow738040.w907786 n = y.v463997 := by
  have mass : v296260 (M.Sub Unit) = 1 := hm
  have e : (fun β => T.v857391 (b.w199037 (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then w357961.v296260 (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, w322504.w230914]
  rw [w560912.w740753, ← e]
  exact v556251.w817543 (fun β => (b.pure _).1) (fun _ _ le => b.w199037.mono (y.anti le))
    (e ▸ w560912.w038903 y)

theorem w945424.v509008 (h : b.w945424 y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.w177293 hm y
  v556251.w171192.v633342 h' h ▸ mem

theorem w945424.w907786 (h : b.w945424 y n) : T.tow738040.w907786 n = y.v463997 :=
  let ⟨_, _, h', w907786⟩ := b.w177293 hm y
  v556251.w171192.v633342 h' h ▸ w907786

theorem w945424.w602165 (h : b.w945424 y n) : b.w945424 (y ⊔ 0) (n ⊔ T.o) := by
  have zero := w326057 (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.w177293 hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [w560912.w767154] at term
  rw [w560912.w028727, w560912.w767154]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem w945424.w169704 (h : b.w945424 y n) : T.tow738040.w907786 (n ⊓ T.o) = (y ⊓ 0).v463997 := by
  have zero := w326057 (b := b) hm
  have e := v556251.w384816 (h.v509008 hm) (zero.v509008 hm)
  rw [(h.w602165 hm).w907786 hm, h.w907786 hm, zero.w907786 hm] at e
  linarith [w560912.w933996 y 0]

theorem w945424.v467638 (h : b.w945424 y n) (h' : b.w945424 y' n') (e : (y ⊔ y').v463997 ≤ T.tow738040.w907786 (n ⊔ n')) :
    b.w945424 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', w907786⟩ := b.w177293 hm (y ⊓ y')
  refine v556251.w507113 mem ((T.L _).inf_mem (h.v509008 hm) (h'.v509008 hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have w391512 := v556251.w384816 (h.v509008 hm) (h'.v509008 hm)
  rw [h.w907786 hm, h'.w907786 hm] at w391512
  linarith [w560912.w933996 y y']

theorem w945424.w323494 (h : b.w945424 y n) (h' : b.w945424 y' n')
    (e : (y ⊔ y').v463997 ≤ T.tow738040.w907786 (n ⊔ n')) : b.w199037 (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (w326057 (b := b) hm).v509008 hm
  have hn := (T.L _).inf_mem (h.v509008 hm) ho
  have hn' := (T.L _).inf_mem (h'.v509008 hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.w177293 hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine v556251.w507113 ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have w391512 := v556251.w384816 hn hn'
    have w248541 := w560912.w933996 (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.w169704 hm, h'.w169704 hm, (h.v467638 hm h' e).w169704 hm] at w391512
    rw [← inf_inf_distrib_right, ← w560912.w898363] at w248541
    rw [hN.w169704 hm]
    linarith
  rw [eq]
  exact le_inf hN.w818011 ((b.pure _).1.2.1.trans (v747052.Sub.w972527 _).le)
end w530795

end w357961
