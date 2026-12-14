module

public import P.M17602

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961
open w903466

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {J : Type*} {x x' : J → X}

private def w441683 (x x' : J → X) (z : X) : Prop := ∀ j, w478944 (x j) (x' j) z

private def v439092 (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ w441683 x x' y ∧ w441683 x x' y' ∧ ∀ z, w441683 x x' z → w478944 y y' z}

private theorem w158489 (w224517 : ∀ j, x j ⊞₂ x' j = 0) : w062227 (v439092 x x') where
  zero := ⟨0, w360789 0, fun _ => w858241 _ _, fun _ => w858241 _ _, fun z _ => by simp [w478944]⟩
  smul c _ := fun ⟨a', o, w488808, ka', hp⟩ => ⟨c • a', w586972 o c, fun j => (w488808 j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).v391426 c⟩
  box a := by
    rintro ⟨a', o, w488808, ka', hp⟩ b ⟨b', o', w091031, kb', hq⟩
    obtain ⟨e, w484628⟩ := w710409 o' o (hq a w488808) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => w478944.box (w224517 j) (w488808 j) (w091031 j),
      fun j => w478944.box (w224517 j) (ka' j) (kb' j), fun z hz => w484628 z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact w478944.w828581 o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem w903466.w746587 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]
    {J : Type*} {x x' : J → X} (w224517 : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, w478944 (x i) (x' i) (x j) ∧ w478944 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, w062227 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, w478944 (x j) (x' j) y :=
  ⟨v439092 x x', w158489 w224517,
    fun j => ⟨⟨x' j, w224517 j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (w661912 _ _).trans (w224517 j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem w560912.w469112.w535262 {L : Type*} [w694147 L] {J : Type} {x x' : J → w560912 L}
    (h : w560912.w469112 x x') :
    ∃ 𝒦 : Set (w560912 L), w062227 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, w560912.w746031 (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := w903466.w746587 h.w224517 fun i j =>
    ⟨(h.w224517 i).w083920.1 (h.w990904 i j).1, (h.w224517 i).w083920.1 (h.w990904 i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.w224517 j).w083920.2 (p j y hy)⟩

end w357961
