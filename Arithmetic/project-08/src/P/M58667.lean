module

public import P.M17602

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961
open w903466

theorem w903466.w746587 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {J : Type*} {x x' : J → X}
    (w224517 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, w478944 (x i) (x' i) (x j) ∧ w478944 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, w062227 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, w478944 (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, w478944 (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → w478944 y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, w360789 0, fun j => w858241 _ _, fun j => w858241 _ _, fun z _ => by simp [w478944]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', w586972 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).v391426 a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', w776711⟩
    obtain ⟨h₁, h₂⟩ := w710409 k h (w776711 y hy) (w776711 y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => w478944.box (w224517 j) (hy j) (hw j), fun j => w478944.box (w224517 j) (hy' j) (hw' j),
      fun z h => h₂ z (w776711 z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact w478944.w772878 h (hz y hy) (hz w hw)
  · exact ⟨x' j, w224517 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (w661912 _ _).trans (w224517 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem w560912.w469112.w535262 {L : Type*} [w694147 L] {J : Type} {x x' : J → w560912 L} (h : w560912.w469112 x x') :
    ∃ 𝒦 : Set (w560912 L), w062227 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, w560912.w746031 (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := w903466.w746587 (x := x) (x' := x') h.w224517 fun i j =>
    ⟨((h.w224517 i).w584887 _).1 (h.w990904 i j).1, ((h.w224517 i).w584887 _).1 (h.w990904 i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.w224517 j).w584887 y).2 (h₃ j y hy)⟩

end w357961
