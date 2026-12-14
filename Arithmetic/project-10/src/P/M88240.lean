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

structure w322504.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : w322504.{u} K) (N : w322504.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  w694423 : ∀ ι [Fintype ι] A, w322504.w553964 (app ι A) = w322504.w553964 A
  w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.v663963 t) = (app κ B).v663963 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * w322504.w553964 (M := N) ((app ι A).map (t.map F.val)) = w322504.w553964 (M := M)
      ((v747052.Sub.v361912 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    w919496.v560712 B ((app κ A).map t) < ε
theorem w322504.w332460 {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : w322504.{u} K) : ∃ N : w322504.{u} K', Nonempty (w322504.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (w898840.w078251 K' M).w581068
  have fin : N.rel (⊤ : N.tov747052.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.w922136, ← φ.w696044, rel]
    exact w898840.w306537 _ _
  obtain ⟨N, rfl⟩ : ∃ N' : w322504.{u} K', N'.tow961244 = N := ⟨⟨N, fin⟩, rfl⟩
  have w463298 : ∀ ι [Fintype ι] S, w553964 (M := N) (φ.app ι S) = ((w898840.w078251 K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.w696044]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (w898840.w618575 K' M ι)
      w694423 ι _ A := (w463298 ι _).trans (w898840.w768316 A)
      w169061 t A := (congrArg _ (w898840.w963152 t A)).trans (φ.w169061 _ _)
      w884161 t A := (congrArg _ (w898840.w399671 t A)).trans (φ.w884161 _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.w169061, w463298]
    exact w898840.w793853 b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := w898840.w119766 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.w169061, w919496.w189959, ← w377411, ← w377411,
      ← ENNReal.toReal_add (w306537 _ _) (w306537 _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace w322504.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : w322504.{u} K} {N N' : w322504.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w077665 (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.w530411 C) = (B.app ι A).w530411 (B.app κ C) := by
  rw [v747052.Sub.w747032, v747052.Sub.w747032, InfHomClass.map_inf, B.w884161, B.w884161, w973575, w973575]
theorem w683917 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (v747052.Sub.v361912 A) = v747052.Sub.v361912 fun j => B.app ι (A j) := by
  simp only [v747052.Sub.v288430, map_finset_inf, Function.comp_def, B.w884161, w973575]
variable [Algebra.IsAlgebraic K K']
private theorem w204006 (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      w553964 (M := M) ((v747052.Sub.v361912 fun _ : Fin n => A).map (w898840.w506487 b s)) =
        w553964 (M := M') ((v747052.Sub.v361912 fun _ : Fin n => A').map (w898840.w506487 b s))) :
    w553964 (M := N) ((B.app ι A).map t) = w553964 (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := w898840.w693740 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (w898840.v598649 b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem w039930 (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U (a i))) =
      w553964 (M := M') (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B.app Unit (U (a i)))) =
      w553964 (M := N') (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [w191203, w191203, ← B.w683917, ← B'.w683917]
  refine B.w204006 B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, w898840.w978505, w898840.w978505]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U (a i))) =
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B.app Unit (U (a i)))) =
      w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun r => t r i) (B.app Unit (U' (a i)))) := B.w039930 B U U' h t a
theorem w317877 (B' : BaseChange M' N') (ψ : M.tov747052.Hom M'.tov747052) (hψ : w289513 ψ) :
    ∃! χ : N.tov747052.Hom N'.tov747052, w289513 χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ w919496.v510590 {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have w825228 : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → w553964 T' = w553964 T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.w204006 B _ _ t fun F n b s => ?_
    rw [← ψ.w683917, ← ψ.w169061, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.w530411 A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.w077665, v747052.Sub.w182493]
    · rw [ψ.w077665, B'.w077665, v747052.Sub.w182493]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, v747052.Sub.v708928 .., v747052.Sub.v708928 ..⟩
  obtain ⟨χ, hχ, ext⟩ := w898840.w605756 w825228 top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (v747052.Sub.v117787 _).symm, (v747052.Sub.v117787 _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine v747052.Hom.ext fun ι _ => w919496.w456796 (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.v560712 S T).le) (fun S T => (hχ.v560712 S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.w169061, e]
theorem w677320 {G : Type} [Group G] (a : w696799 G M) :
    ∃ b : w696799 G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.w317877 B (a.hom g) (a.w880008 g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (v747052.Hom.v011996 _) ⟨w289513.v011996 N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [v747052.Hom.v179357, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end w322504.BaseChange

end w357961
