module

public import P.M18843
public import P.M38715
public import P.M53332
public import P.M56139
public import P.M80717

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w454377
open w357961 MeasureTheory

theorem w104688 {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w367478 {a b : w560912 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem w083121 {b : w560912 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.v933416 r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem w554559 {a b : w560912 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.w199037 (a.step c ⊔ b.step c') = v.w199037 (a.step c) ⊔ v.w199037 (b.step c')) :
    (v.w893878 (a ⊔ b)).pt.1 = (v.w893878 a).pt.1 ⊔ (v.w893878 b).pt.1 := by
  have key : (fun β : ℝ => v.T.w857491 (-β) (v.w199037 ((a ⊔ b).step β))) =
      fun β => v.T.w857491 (-β) (v.w199037 (a.step β)) ⊔ v.T.w857491 (-β) (v.w199037 (b.step β)) := by
    funext β
    show v.T.w857491 (-β) (v.w199037 (a.step β ⊔ b.step β)) = _
    rw [hex, v556251.w268126 (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.w255624 (a ⊔ b) (w367478 ha hb)
  rw [key] at h1
  exact h1.unique (w104688 (v.w255624 a ha) (v.w255624 b hb))

theorem w119089 (a b : w560912 𝔏) (r : ℝ) : w560912.w282760 a b r = (a ⊔ b.v933416 r).v463997 - (b.v933416 r).v463997 := by
  rw [w560912.w740753, w560912.w740753,
    ← integral_sub (w560912.w038903 _) (w560912.w038903 _)]
  unfold w560912.w282760
  congr 1
  funext c
  have e1 : (a ⊔ b.v933416 r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.v933416 r).step c = b.step (c - r) := rfl
  rw [w919496.w759258, e1, e2]
  ring

theorem w101263 {a b : w560912 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.w199037 (a.step c ⊔ b.step c') = v.w199037 (a.step c) ⊔ v.w199037 (b.step c')) (r : ℝ) :
    v887503.w282760 (v.w893878 a) (v.w893878 b) r = (a ⊔ b.v933416 r).v463997 - (b.v933416 r).v463997 := by
  have w800729 : w529494.shift r (v.w893878 b).pt = (v.w893878 (b.v933416 r)).pt := by
    apply Subtype.ext
    rw [v.w495249]
    show ((v.T.tow738040.shift r Unit) (v.w893878 b).pt).1 = _
    rw [v.T.w056433 (-r) (v.w893878 b).pt, neg_neg]
  have hex' : ∀ c c', v.w199037 (a.step c ⊔ (b.v933416 r).step c') =
      v.w199037 (a.step c) ⊔ v.w199037 ((b.v933416 r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.w893878 a).pt ⊔ (v.w893878 (b.v933416 r)).pt = (v.w893878 (a ⊔ b.v933416 r)).pt := by
    apply Subtype.ext
    rw [w554559 v ha (w083121 hb r) hex']
    rfl
  unfold v887503.w282760
  rw [w800729, w919496.w759258, hj]
  show v.w907786 (v.w893878 (a ⊔ b.v933416 r)) - v.w907786 (v.w893878 (b.v933416 r)) = _
  rw [v.w023221, v.w023221]

theorem w988983 {a b : w560912 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.w199037 (a.step c ⊔ b.step c') = v.w199037 (a.step c) ⊔ v.w199037 (b.step c')) :
    dist (v.w893878 a) (v.w893878 b) = dist a b := by
  have hex' : ∀ c c', v.w199037 (b.step c ⊔ a.step c') = v.w199037 (b.step c) ⊔ v.w199037 (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [v887503.w299754, w560912.w299754]
  simp_rw [w101263 v ha hb hex, w101263 v hb ha hex', w119089]

end w883580.w454377
