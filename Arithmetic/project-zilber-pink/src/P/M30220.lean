module

public import P.M85005
public import P.M51193
public import P.M35296
public import P.M21322
public import P.M60539

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

theorem w646105 (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    w837720 K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [w837720, Matrix.one_apply] <;> split_ifs <;> simp

theorem w561488 (A : v746865) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    w322504.w553964 (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.v857391 (A.w199037 P S ⊔ A.w199037 P S') := by
  have h := w405581 P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.w530411 S')
  rw [A.w099784, A.w789482, w646105, v747052.Sub.w182493, v747052.Sub.w182493,
    v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.v117787] at h
  exact h

theorem w487627 (A : v746865) : w719885 A := by
  classical
  intro P ι _ S S'
  have hX := A.w087250 P S
  have hY := A.w087250 P S'
  have w911548 : A.w199037 P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have w373938 : A.w199037 P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have w539497 := v517067.w440189 w911548 zero_le_one
  have w387513 := v517067.w440189 w373938 zero_le_one
  have w741615 := v517067.w440189 (sup_le w911548 w373938) zero_le_one
  have hm := (A.pl P).T.w680505 (A := (A.pl P).T.w247121 1 (A.w199037 P S))
    (a := (A.pl P).T.w857491 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.w247121 1 (A.w199037 P S'))
    (b := (A.pl P).T.w857491 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.w247121 1 (A.w199037 P S) ⊔ (A.pl P).T.w247121 1 (A.w199037 P S') =
      (A.w199037 P S ⊔ A.w199037 P S') ⊔ (A.pl P).T.w857491 1 ((A.pl P).T.o.pow ι) := by
    simp only [v556251.w247121]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [v556251.w247121, w924590.w899563] at hm
  have w524152 : (A.pl P).T.rel ((A.pl P).T.w247121 1 (A.w199037 P S) ⊓ (A.pl P).T.w247121 1 (A.w199037 P S'))
      ((A.pl P).T.w857491 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [v556251.w247121] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨w539497, w387513⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add w539497 w387513, ENNReal.toReal_add w741615 (by simpa only [v556251.w247121] using w524152)] at hr
  have hl := w322504.w863387 (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [w561488 A P S S', A.w884336, A.w884336] at hl
  simp only [v556251.v857391, v556251.w247121] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem w855574 (A : v746865) : w062931 A :=
  w622576 (w487627 A)

end w883580
