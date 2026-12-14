module

public import P.M58991
public import P.M07387

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961
open w903466 v767560 w560912
namespace v556251

structure w286355 (T : v556251) (𝔏 : Type) [w694147 𝔏] where
  w136977 : v296260 𝔏 = 1
  w199037 : 𝔏 →o T.tov747052.Sub Unit
  pure : ∀ S, T.v229830 (w199037 S)
  w324993 : ∀ S, T.v857391 (w199037 S) = val S

namespace w286355
variable {T : v556251}

theorem w847797 : T.o ∈ T.L Unit := w972527 T.o ▸ T.w217317 Unit
theorem w323218 : T.o ∈ T.C Unit := T.w455080 Unit w847797
theorem w848476 : (v887503.o : T.tow738040.X).pt.1 = T.o := w972527 T.o
theorem w380054 (r : ℝ) (A : T.L Unit) : (w529494.shift r A).1 = T.w857491 (-r) A.1 := by
  rw [T.w056433, neg_neg]; rfl
theorem w548129 : w529494.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem w995036 {F G : T.tow738040.X} (h : F.pt.1 = G.pt.1) : F = G := v887503.ext (Subtype.ext h)
theorem w600942 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.tow738040.w907786 A ≤ T.tow738040.w907786 B :=
  (T.tow738040.w391940 ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem w798218 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.w857491 (-c) (T.w857491 c A) = A := by
  rw [← w571527 _ _ hA, neg_add_cancel, w033000 hA]
theorem w216969 (F G : T.tow738040.X) (r : ℝ) :
    v887503.w282760 F G r = T.tow738040.w907786 F.pt.1 - T.tow738040.w907786 (F.pt.1 ⊓ T.w857491 (-r) G.pt.1) := by
  rw [← w380054]; rfl
theorem w839104 (F G : T.tow738040.X) (r : ℝ) :
    v887503.w282760 F G r = T.tow738040.w907786 (F.pt.1 ⊔ T.w857491 (-r) G.pt.1) - T.tow738040.w907786 (T.w857491 (-r) G.pt.1) := by
  rw [← w380054, v887503.w282760, w919496.w759258]; rfl

variable {𝔏 : Type} [w694147 𝔏] (P : T.w286355 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem w479518 (S : 𝔏) : P.w199037 S ∈ T.C Unit := (P.pure S).1
theorem w347604 (S : 𝔏) : P.w199037 S ≤ T.o := w972527 T.o ▸ (P.pure S).2.1
theorem w557385 : P.w199037 ⊤ = T.o := by
  rw [← w972527 T.o]
  refine (P.pure ⊤).v561332 w891229.1 (P.pure ⊤).2.1 ?_
  rw [w891229.2, P.w324993, ← v296260, P.w136977]
  simp
theorem w422231 : P.w199037 ⊥ = ⊥ :=
  (w762388.1.v561332 (P.pure ⊥) bot_le (by rw [w762388.2, P.w324993, w694147.val_bot])).symm

def w945424 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.w857491 (-β) (P.w199037 (s β))) n

theorem w975088 (hs : w181190 s) : ∃ n ∈ T.L Unit, P.w945424 s n ∧ T.tow738040.w907786 n = ∫ β, w499190 s β := by
  have e : (fun β => T.v857391 (P.w199037 (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = w499190 s := by
    funext β
    simp [w499190, P.w324993, P.w136977]
  have anti : Antitone fun β => P.w199037 (s β) := P.w199037.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, w907786⟩ := w817543 (fun β => P.pure (s β)) anti (e ▸ hs.w306626)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, w933511 (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.w557385, w972527]⟩ sup hn, e ▸ w907786⟩

variable {P}
theorem w945424.le (h : P.w945424 s n) (β : ℝ) : T.w857491 (-β) (P.w199037 (s β)) ≤ n := h.1 (mem_range_self β)
theorem w945424.w741303 (h : P.w945424 s n) {U : T.Sub Unit} (hU : ∀ β, T.w857491 (-β) (P.w199037 (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem w945424.w863430 (h : P.w945424 s n) (hs : w181190 s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.w975088 hs
  h'.unique h ▸ hm
theorem w945424.w543696 (h : P.w945424 s n) (hs : w181190 s) : n ∈ T.C Unit := T.w455080 Unit (h.w863430 hs)
theorem w945424.w907786 (h : P.w945424 s n) (hs : w181190 s) : T.tow738040.w907786 n = ∫ β, w499190 s β :=
  let ⟨_, _, h', w573381⟩ := P.w975088 hs
  h'.unique h ▸ w573381
theorem w945424.mono (h : P.w945424 s n) (h' : P.w945424 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.w741303 fun β => ((w369498 _ (P.w479518 _) (P.w479518 _)).2 (P.w199037.monotone (le β))).trans (h'.le β)

private theorem w945424.w962675 {c : ℝ} (h : P.w945424 (fun β => s (β - c)) n') (h' : P.w945424 s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.w857491 (-c) n :=
  h.w741303 fun β => by
    rw [show -β = -c + -(β - c) by ring, w571527 _ _ (P.w479518 _)]
    exact (w369498 _ (T.w647272 _ _ (P.w479518 _)) hn).2 (h'.le _)

theorem w945424.w857491 (h : P.w945424 s n) (hs : w181190 s) (c : ℝ) : P.w945424 (fun β => s (β - c)) (T.w857491 (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.w975088 (hs.v121055 c)
  have w618577 := T.w455080 Unit hm
  have back : n ≤ T.w857491 (- -c) m := w945424.w962675 (s := fun β => s (β - c)) (by simpa using h) h' w618577
  have := (w369498 (-c) (h.w543696 hs) (T.w647272 _ _ w618577)).2 back
  rw [neg_neg, w798218 w618577] at this
  rwa [le_antisymm this (h'.w962675 h (h.w543696 hs))]

theorem w945424.v479243 (h : P.w945424 s n) (h' : P.w945424 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.w945424 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.w857491 (-β) (P.w199037 (s β ⊔ s' β)) = T.w857491 (-β) (P.w199037 (s β)) ⊔ T.w857491 (-β) (P.w199037 (s' β)) := fun β => by
    rw [← w268126 _ (P.w479518 _) (P.w479518 _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.w199037.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.w199037.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.w741303 fun β => le_sup_left.trans (hU' β)) (h'.w741303 fun β => le_sup_right.trans (hU' β))

theorem w945424.v950857 (h : P.w945424 s n) (hs : w181190 s) : ∃ F : T.tow738040.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.w447613
  refine v556251.v950857 (h.w863430 hs) (φ := R) ⟨?_, h.w741303 fun β => ?_⟩
  · simpa only [low _ le_rfl, P.w557385, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((w369498 _ (P.w479518 _) w323218).2 (P.w347604 _)).trans (w884251 (neg_le_neg hβ) w323218)
    · rw [high β hβ, P.w422231, w831405]
      exact bot_le

theorem w326057 : P.w945424 (0 : w560912 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [w767154]
    split_ifs with h
    · rw [P.w557385]
      exact T.w181628 _ (neg_nonneg.2 h) _ w323218
    · rw [P.w422231, w831405]
      exact bot_le
  · simpa only [w767154, le_refl, ite_true, P.w557385, neg_zero, w033000 w323218] using hU (mem_range_self 0)

variable {y y' : w560912 𝔏} {F G : T.tow738040.X}

theorem w945424.w728865 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) (r : ℝ) : v887503.w282760 F G r ≤ w560912.w282760 y y' r := by
  obtain ⟨m, hm, hj, w907786⟩ := P.w975088 (hy.v467638 (hy'.v121055 r))
  have le : m ≤ F.pt.1 ⊓ T.w857491 (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.w857491 hy' r) fun _ => inf_le_right)
  rw [w216969, w560912.w282760, hy.w115940 (hy'.v121055 r), ← w907786, h.w907786 hy]
  exact sub_le_sub_left (w600942 hm ((T.L Unit).inf_mem F.pt.2 (w366062 _ G.pt.2)) le) _

theorem w945424.w888895 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    v887503.w282760 F G r = w560912.w282760 y y' r := by
  rw [w839104, w560912.w282760, hy.w289385 (hy'.v121055 r), (h'.w857491 hy' r).w907786 (hy'.v121055 r),
    (h.v479243 (h'.w857491 hy' r) fun _ => cmp _ _).w907786 (hy.v479243 (hy'.v121055 r))]

theorem w945424.v591684 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) : dist F G ≤ dist y y' := by
  rw [v887503.w299754, w560912.w299754]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((v887503.w119537 F G).add (v887503.w119537 G F))
    ((hy.w119537 hy').add (hy'.w119537 hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.w728865 h' hy hy' r) (h'.w728865 h hy' hy r)

theorem w945424.v930172 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [v887503.w299754, w560912.w299754, h.w888895 h' hy hy' cmp, h'.w888895 h hy' hy fun a b => (cmp b a).symm]

theorem w945424.w904648 (h : P.w945424 y.step F.pt.1) (hy : w181190 y.step) : dist F v887503.o = w225675 y := by
  refine h.v930172 (w848476 (T := T) ▸ w326057) hy w072133.w321324 fun a b => ?_
  rw [w767154]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem w480488 : ∃ w893878 : w560912 𝔏 → T.tow738040.X, Continuous w893878 ∧
    ∀ y : w560912 𝔏, (range y.step).Finite → P.w945424 y.step (w893878 y).pt.1 := by
  have ex : ∀ y : {y : w560912 𝔏 | (range y.step).Finite}, ∃ F : T.tow738040.X, P.w945424 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.w975088 (w408578 y.2)
    obtain ⟨F, rfl⟩ := hn.v950857 (w408578 y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have w994276 : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).v591684 (hf y') (w408578 y.2) (w408578 y'.2)
  refine ⟨w524577.extend f,
    (w524577.uniformContinuous_extend w994276.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [w524577.extend_eq w994276.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end w286355
end v556251
end w357961
