module

public import P.M23373
public import P.M64110
import P.M49735
import P.M19448

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w322504.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : w322504.{u} K)
    (N : w322504.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  w694423 : ∀ ι [Fintype ι] A, w322504.w553964 (app ι A) = w322504.w553964 A
  w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.v663963 t) = (app κ B).v663963 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * w322504.w553964 (M := N) ((app ι A).map (t.map F.val)) = w322504.w553964 (M := M)
      ((v747052.Sub.v361912 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), w919496.v560712 B ((app κ A).map t) < ε

private theorem w562736 {R : Type} [CommRing R] {N : w322504.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : w919496.v560712 C X < ε := by
  rw [w919496.w189959, ← w322504.w377411, ← w322504.w377411, add_comm,
    ← ENNReal.toReal_add (w322504.w306537 _ _) (w322504.w306537 _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem w322504.w332460 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : w322504.{u} K) :
    ∃ N : w322504.{u} K', Nonempty (w322504.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := w924590.w581068 (w898840.w078251 K' M)
  have hfin : N.rel (⊤ : N.tov747052.Sub Unit) ⊥ ≠ ∞ := by
    rw [← v747052.Hom.w922136 φ (ι := Unit), ← v747052.Hom.w696044 φ (ι := Unit), hrel]
    exact w898840.w306537 _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (w898840.w618575 K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← v747052.Hom.w696044 φ (ι := ι), hrel]
    exact w898840.w768316 A
  · intro ι κ _ _ t A
    simp [w898840.w963152, φ.w169061]
  · intro ι κ _ _ t C
    simp [w898840.w399671, φ.w884161]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.w169061, ← v747052.Hom.w696044 φ (ι := κ), hrel]
    exact w898840.w793853 b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := w898840.w119766 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.w169061]
    exact w562736 hS

namespace w322504.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : w322504.{u} K} {N N' : w322504.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w077665 (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.w530411 C) = (B.app ι A).w530411 (B.app κ C) := by
  rw [v747052.Sub.w747032, InfHomClass.map_inf, B.w884161, B.w884161, w973575, w973575,
    ← v747052.Sub.w747032]

theorem w683917 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (v747052.Sub.v361912 A) = v747052.Sub.v361912 fun j => B.app ι (A j) := by
  simp only [v747052.Sub.v288430, map_finset_inf, Function.comp_def, B.w884161, w973575]

variable [Algebra.IsAlgebraic K K']

private theorem w204006 (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      w553964 (M := M) ((v747052.Sub.v361912 fun _ : Fin n => A).map (w898840.w506487 b s)) =
        w553964 (M := M') ((v747052.Sub.v361912 fun _ : Fin n => A').map (w898840.w506487 b s))) :
    w553964 (M := N) ((B.app ι A).map t) = w553964 (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := w898840.w693740 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (w898840.v598649 b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem w039930 (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U (a i))) =
      w553964 (M := M') (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B.app Unit (U (a i)))) =
      w553964 (M := N') (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [w322504.w191203, w322504.w191203, ← B.w683917, ← B'.w683917]
  refine w204006 B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [w898840.w978505, w898840.w978505]
  exact h (w898840.w506487 b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U (a i))) =
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B.app Unit (U (a i)))) =
      w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.w039930 B U U' h t a

theorem w317877 (B' : BaseChange M' N') (ψ : M.tov747052.Hom M'.tov747052) (hψ : w289513 ψ) :
    ∃! χ : N.tov747052.Hom N'.tov747052, w289513 χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have w313712 (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → w553964 C' = w553964 C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (w204006 B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.w683917, ← ψ.w169061]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.w530411 A₂, Matrix.fromCols t₁ t₂,
      by rw [B.w077665, v747052.Sub.w182493],
      by rw [ψ.w077665, B'.w077665, v747052.Sub.w182493]⟩
  have w428092 {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, v747052.Sub.v708928 _ _ _, v747052.Sub.v708928 _ _ _⟩
  have w692779 (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ w919496.v510590 {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, w325582⟩ := w898840.w605756 hlg
    (fun ι _ => by simpa using w313712 ι ⊤) hsup w428092 w692779
  have w081033 (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    w325582 ι _ _ (w313712 ι A)
  refine ⟨χ, ⟨hχ, w081033⟩, fun χ' ⟨hχ', w819099⟩ => v747052.Hom.ext fun ι _ C => w919496.w015167 ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (w919496.w678893 _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := w919496.w654087 (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.v560712, χ'.w169061, w819099, ← w081033, ← χ.w169061, hχ.v560712, w919496.w640794 _ C] at h₁
  linarith

theorem w677320 {G : Type} [Group G] (a : w696799 G M) :
    ∃ b : w696799 G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.w317877 B (a.hom g) (a.w880008 g)
  choose χ hχ using fun g => (hE g).exists
  have w759487 : χ 1 = v747052.Hom.v011996 N.tov747052 :=
    (hE 1).unique (hχ 1) ⟨w289513.v011996 N, fun ι _ A => by rw [v747052.Hom.v785965, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [v747052.Hom.v179357, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [w759487, v747052.Hom.v785965], fun g h ι _ A => by
    rw [hmul, v747052.Hom.v179357]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end w322504.BaseChange

end w357961
