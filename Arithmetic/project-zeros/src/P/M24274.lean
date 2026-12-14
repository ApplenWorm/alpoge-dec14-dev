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

theorem w847797 : T.o ∈ T.L Unit := by simpa only [w972527] using T.w217317 Unit
theorem w323218 : T.o ∈ T.C Unit := T.w455080 Unit w847797
theorem w848476 : (v887503.o : T.tow738040.X).pt.1 = T.o := w972527 T.o
theorem w380054 (r : ℝ) (A : T.L Unit) : (w529494.shift r A).1 = T.w857491 (-r) A.1 := by
  rw [T.w056433, neg_neg]; rfl
theorem w548129 : w529494.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem w995036 {F G : T.tow738040.X} (h : F.pt.1 = G.pt.1) : F = G := v887503.ext (Subtype.ext h)
theorem w600942 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.tow738040.w907786 A ≤ T.tow738040.w907786 B := w919496.w472769 (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem w798218 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.w857491 (-c) (T.w857491 c A) = A := by
  rw [← w571527 _ _ hA, neg_add_cancel, w033000 hA]
theorem w216969 (F G : T.tow738040.X) (r : ℝ) :
    v887503.w282760 F G r = T.tow738040.w907786 F.pt.1 - T.tow738040.w907786 (F.pt.1 ⊓ T.w857491 (-r) G.pt.1) := by
  rw [v887503.w282760, w919496.rel, ← w380054]; rfl
theorem w839104 (F G : T.tow738040.X) (r : ℝ) :
    v887503.w282760 F G r = T.tow738040.w907786 (F.pt.1 ⊔ T.w857491 (-r) G.pt.1) - T.tow738040.w907786 (T.w857491 (-r) G.pt.1) := by
  rw [v887503.w282760, w919496.w759258, ← w380054]; rfl

variable {𝔏 : Type} [w694147 𝔏] (P : T.w286355 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem w479518 (S : 𝔏) : P.w199037 S ∈ T.C Unit := (P.pure S).1
theorem w347604 (S : 𝔏) : P.w199037 S ≤ T.o := w972527 T.o ▸ (P.pure S).2.1
theorem w557385 : P.w199037 ⊤ = T.o := by
  have h := w891229 (T := T) (ι := Unit)
  rw [← w972527 T.o]
  refine v229830.v561332 (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.w324993, show val (⊤ : 𝔏) = v296260 𝔏 from rfl, P.w136977]; simp
theorem w422231 : P.w199037 ⊥ = ⊥ :=
  (v229830.v561332 (w762388 (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.w324993, w694147.val_bot, (w762388 (T := T) (ι := Unit)).2])).symm

def w945424 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.w857491 (-β) (P.w199037 (s β))) n

theorem w975088 (hs : w181190 s) : ∃ n ∈ T.L Unit, P.w945424 s n ∧ T.tow738040.w907786 n = ∫ β, w499190 s β := by
  have e : ∀ b, (T.v857391 (P.w199037 (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = w499190 s b := fun b => by
    rw [P.w324993, w499190, Fintype.card_unit, Nat.cast_one, ← P.w136977]
  have anti : Antitone fun b => P.w199037 (s b) := P.w199037.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, w573381⟩ := w817543 (fun b => P.pure (s b)) anti (by simpa only [e] using hs.w306626)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, w933511 (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.w199037 ha).trans (P.w557385.trans (w972527 T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using w573381

variable {P}
theorem w945424.le (h : P.w945424 s n) (β : ℝ) : T.w857491 (-β) (P.w199037 (s β)) ≤ n := h.1 (mem_range_self β)
theorem w945424.w741303 (h : P.w945424 s n) {U : T.Sub Unit} (hU : ∀ β, T.w857491 (-β) (P.w199037 (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem w945424.w863430 (h : P.w945424 s n) (hs : w181190 s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.w975088 hs
  rwa [IsLUB.unique h hj]
theorem w945424.w543696 (h : P.w945424 s n) (hs : w181190 s) : n ∈ T.C Unit := T.w455080 _ (h.w863430 hs)
theorem w945424.w907786 (h : P.w945424 s n) (hs : w181190 s) : T.tow738040.w907786 n = ∫ β, w499190 s β := by
  obtain ⟨m, -, hj, w573381⟩ := P.w975088 hs
  rwa [IsLUB.unique h hj]
theorem w945424.mono (h : P.w945424 s n) (h' : P.w945424 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.w741303 fun β => ((w369498 _ (P.w479518 _) (P.w479518 _)).2 (P.w199037.monotone (le β))).trans (h'.le β)

theorem w945424.w857491 (h : P.w945424 s n) (hs : w181190 s) (c : ℝ) : P.w945424 (fun β => s (β - c)) (T.w857491 (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.w975088 (hs.v121055 c)
  have hn := h.w543696 hs
  have w618577 := hm.w543696 (hs.v121055 c)
  suffices e : m = T.w857491 (-c) n by rwa [← e]
  refine le_antisymm (hm.w741303 fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, w571527 _ _ (P.w479518 _)]
    exact (w369498 _ (T.w647272 _ _ (P.w479518 _)) hn).2 (h.le _)
  · have : n ≤ T.w857491 c m := h.w741303 fun β => by
      have := (w369498 c (T.w647272 _ _ (P.w479518 _)) w618577).2 (hm.le (β + c))
      rwa [← w571527 _ _ (P.w479518 _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((w369498 _ hn (T.w647272 _ _ w618577)).2 this).trans_eq (w798218 w618577 c)

theorem w945424.v479243 (h : P.w945424 s n) (h' : P.w945424 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.w945424 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (w369498 (-β) (P.w479518 a) (P.w479518 b)).2 (P.w199037.monotone e)
    exact sup_le (h.w741303 fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.w741303 fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem w945424.v950857 (h : P.w945424 s n) (hs : w181190 s) : ∃ F : T.tow738040.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.w447613
  refine v556251.v950857 (h.w863430 hs) (φ := R) ⟨?_, h.w741303 fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.w557385] at this
  · rcases le_total β R with hβ | hβ
    · exact ((w369498 _ (P.w479518 _) w323218).2 (P.w347604 _)).trans
        (w884251 (neg_le_neg hβ) w323218)
    · rw [high _ hβ, P.w422231, w831405]; exact bot_le

theorem w326057 : P.w945424 (0 : w560912 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [w767154]
    split_ifs with hβ
    · rw [P.w557385]; exact T.w181628 _ (neg_nonneg.2 hβ) _ w323218
    · rw [P.w422231, w831405]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [w767154, le_refl, ↓reduceIte, P.w557385, neg_zero, w033000 w323218] using this

variable {y y' : w560912 𝔏} {F G : T.tow738040.X}

theorem w945424.w728865 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) (r : ℝ) : v887503.w282760 F G r ≤ w560912.w282760 y y' r := by
  have hm := h'.w857491 hy' r
  obtain ⟨k, hk, hj, w573381⟩ := P.w975088 (hy.v467638 (hy'.v121055 r))
  have le : k ≤ F.pt.1 ⊓ T.w857491 (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := w600942 hk ((T.L Unit).inf_mem F.pt.2 (w366062 _ G.pt.2)) le
  rw [w216969, h.w907786 hy, w560912.w282760, hy.w115940 (hy'.v121055 r)]
  linarith

theorem w945424.w888895 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    v887503.w282760 F G r = w560912.w282760 y y' r := by
  have hm := h'.w857491 hy' r
  have hsup := h.v479243 hm fun β => cmp β (β - r)
  rw [w839104, hsup.w907786 (hy.v479243 (hy'.v121055 r)), hm.w907786 (hy'.v121055 r), w560912.w282760,
    hy.w289385 (hy'.v121055 r)]

theorem w945424.v591684 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) : dist F G ≤ dist y y' := by
  rw [v887503.w299754, w560912.w299754]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((v887503.w119537 F G).add (v887503.w119537 G F)) ((hy.w119537 hy').add
    (hy'.w119537 hy)) fun r => add_le_add (h.w728865 h' hy hy' r) (h'.w728865 h hy' hy r)) zero_le_two)

theorem w945424.v930172 (h : P.w945424 y.step F.pt.1) (h' : P.w945424 y'.step G.pt.1) (hy : w181190 y.step)
    (hy' : w181190 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [v887503.w299754, w560912.w299754]
  simp only [h.w888895 h' hy hy' cmp, h'.w888895 h hy' hy fun a b => (cmp b a).symm]

theorem w945424.w904648 (h : P.w945424 y.step F.pt.1) (hy : w181190 y.step) : dist F v887503.o = w225675 y := by
  have h0 : P.w945424 (0 : w560912 𝔏).step (v887503.o : T.tow738040.X).pt.1 := by rw [w848476]; exact w326057
  exact h.v930172 h0 hy w072133.w321324 fun a b => by rw [w767154]; split_ifs <;> simp

variable (P) in
theorem w480488 : ∃ w893878 : w560912 𝔏 → T.tow738040.X, Continuous w893878 ∧
    ∀ y : w560912 𝔏, (range y.step).Finite → P.w945424 y.step (w893878 y).pt.1 := by
  let S := {y : w560912 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.tow738040.X, P.w945424 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.w975088 (w408578 y.2)
    obtain ⟨F, hF⟩ := hn.v950857 (w408578 y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have w994276 : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).v591684 (hf y') (w408578 y.2) (w408578 y'.2)
  have w615437 := isUniformInducing_val S
  have w726233 : DenseRange ((↑) : S → w560912 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact w524577
  refine ⟨(w615437.isDenseInducing w726233).extend f,
    (uniformContinuous_uniformly_extend w615437 w726233 w994276.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind w615437 w726233 w994276.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.tow738040.X => P.w945424 y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end w286355
end v556251
end w357961
