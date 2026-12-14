module
public import P.M10891
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace w883580.Field
open w357961

def v240138 {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : v746865)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (v675756 b (a • (1 : Matrix κ κ L))) ≤ S

abbrev v921748 (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // w767388 L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [w900527 : Fintype D]
  [w577489 : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : v746865
  deg : v622112 A
  w727006 : deg.w339979 2000
  exact : w230002 A
  frob : w347031 A
  W : w058570 L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.v968609 S' ∧ w919496.v560712 S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  w878645 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), w322504.w553964 (e κ S) = Fintype.card D * w322504.w553964 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (v675756 b t)
  w578560 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.v663963 t) = (e κ' S).v663963 (v675756 b t)
  w100757 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), v240138 b A S → ∃ S', e κ S' = S
  w921794 : ∀ (g : w354531 v642603) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  w196184 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = v747052.Sub.v361912 fun _ : D => U
  w645920 : ∀ (x : w142571 v642603) (a : ℝ), x.v818032 → (W.F x).step a = ext Unit ((A.F x).step a)
  w918207 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.v968609 S → A.v968609 (e κ S)
  w997313 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.v968609 U → W.v968609 (ext κ U)
  w670872 : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  w136030 : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (w670872 σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ w660200 b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.w546686 ℓ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S)
  w009409 : ∀ (P : Nat.Primes), w767388 L P → ∀ (ι : 𝓞 L →+* w637941 P) (g : w354531 v642603) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (w264314 ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (w264314 ω ι κ))
  w099784 : ∀ (P : Nat.Primes), w767388 L P → ∀ (ι : 𝓞 L →+* w637941 P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.w530411 S'))).map (w264314 ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (w264314 ω ι κ)).w530411 ((A.red P (e κ' S')).map (w264314 ω ι κ'))
  w738573 : ∀ (P : Nat.Primes), w767388 L P → ∀ (ι : 𝓞 L →+* w637941 P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (w264314 ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (w264314 ω ι κ')
  w027194 : ∀ (P : Nat.Primes), w767388 L P → ∀ (ι : 𝓞 L →+* w637941 P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (w264314 ω ι Unit) = A.red P U

attribute [instance] Ext.w900527 Ext.w577489

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def w445346 {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def w152852 (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.v968609 (y.step a)

def w866283 (p : v921748 L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure v166225 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  w683382 : ∀ p : v921748 L, v640539 L (𝓞 L) W.M p.1.P p.1.v113605
  res : ∀ p : v921748 L, w507421 (w683382 p) p.1.ι (A.res p.1.P).M
  w509221 : ∀ (p : v921748 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (w264314 ω p.1.ι κ)
  w167406 : ∀ p : v921748 L, (w683382 p).T.w696799 (w354531 v642603)
  w774904 : ∀ (p : v921748 L) (g : w354531 v642603) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (w167406 p).app g ((w683382 p).w199037 S) = (w683382 p).w199037 ((W.act.hom g).app κ S)
  w956883 : ∀ (p : v921748 L) (g : w354531 v642603) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (w683382 p).T.C κ, (w167406 p).app g ((w683382 p).v847465 t S) = (w683382 p).v847465 t ((w167406 p).app g S)
  w824971 : ∀ (p : v921748 L), ∀ U ∈ W.v160903, ∀ U' ∈ W.v160903, (w683382 p).w199037 (U ⊔ U') = (w683382 p).w199037 U ⊔ (w683382 p).w199037 U'
  w981906 : ∀ (P : Nat.Primes) (s : Finset (v921748 L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (w683382 p).v918804 t S ≤ A.w546686 P (v675756 ω t) (e κ S)

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def v485645 (p : v921748 L) : w877358 (h.W.M.Sub Unit) := (h.w683382 p).v485645

def w420401 (p : v921748 L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).w420401 y

end v166225

end w883580.Field
