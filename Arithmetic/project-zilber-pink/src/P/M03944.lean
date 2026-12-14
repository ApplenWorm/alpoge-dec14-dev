module
public import P.M51880

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

structure w493996 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : v746865) where
  W : w058570 L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  w878645 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), w322504.w553964 (e κ S) = Fintype.card D * w322504.w553964 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (v675756 b t)
  w578560 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.v663963 t) = (e κ' S).v663963 (v675756 b t)
  w975706 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), v240138 b A (e κ S)
  w100757 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), v240138 b A S → ∃ S', e κ S' = S
  w921794 : ∀ (g : w354531 v642603) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  w196184 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = v747052.Sub.v361912 fun _ : D => U
  w645920 : ∀ (x : w142571 v642603) (a : ℝ), x.v818032 → (W.F x).step a = ext Unit ((A.F x).step a)

def w493996.w858548 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* w637941 P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : w613781.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (w613781.e κ S)).map (w264314 ω ι κ)

def w370318 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : v746865)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ w613781 : w493996 L b A,
      (∀ {κ : Type} [Fintype κ] (S : w613781.W.M.Sub κ), w613781.W.v968609 S → A.v968609 (w613781.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.v968609 U → w613781.W.v968609 (w613781.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : w613781.W.M.Sub κ), ∀ ε > 0, ∃ S', w613781.W.v968609 S' ∧ w919496.v560712 S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : w613781.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.w546686 ℓ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S)) ∧
      ∀ (P : Nat.Primes), w767388 L P → ∀ ι : 𝓞 L →+* w637941 P,
        (∀ (g : w354531 v642603) {κ : Type} [Fintype κ] [DecidableEq κ] (S : w613781.W.M.Sub κ),
          w613781.w858548 ω ι ((w613781.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (w613781.w858548 ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : w613781.W.M.Sub κ)
          (S' : w613781.W.M.Sub κ'), w613781.w858548 ω ι (S.w530411 S') = (w613781.w858548 ω ι S).w530411 (w613781.w858548 ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : w613781.W.M.Sub κ), (w613781.w858548 ω ι S).map (t.map ι) ≤ w613781.w858548 ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, w613781.w858548 ω ι (w613781.ext Unit U) = A.red P U

end w883580.Field
