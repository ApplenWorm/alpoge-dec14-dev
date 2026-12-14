module
public import P.M10891
public import P.M02088
public import P.M35296
public import P.M21322
public import P.M60539

@[expose] public section

noncomputable section
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

theorem w807371 {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem w561488 (Z : w507421 B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    w322504.w553964 (M := R) (Z.red S ⊔ Z.red S') = B.T.v857391 (B.w199037 S ⊔ B.w199037 S') := by
  have h := Z.w920861 (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.w530411 S')
  rw [Z.w099784, B.w789482, B.w373961, w807371, v747052.Sub.w182493, v747052.Sub.w182493,
    v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.v117787] at h
  exact h

theorem w487627 (Z : w507421 B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.v857391 (B.T.w247121 1 (B.w199037 S) ⊓ B.T.w247121 1 (B.w199037 S')) = w322504.w553964 (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.w087250 S
  have hY := B.w087250 S'
  have w911548 : B.w199037 S ≤ B.T.o.pow κ := hX.1.2.1
  have w373938 : B.w199037 S' ≤ B.T.o.pow κ := hY.1.2.1
  have w539497 := v517067.w440189 w911548 zero_le_one
  have w387513 := v517067.w440189 w373938 zero_le_one
  have w741615 := v517067.w440189 (sup_le w911548 w373938) zero_le_one
  have hm := B.T.w680505 (A := B.T.w247121 1 (B.w199037 S)) (a := B.T.w857491 1 (B.T.o.pow κ))
    (B := B.T.w247121 1 (B.w199037 S')) (b := B.T.w857491 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.w247121 1 (B.w199037 S) ⊔ B.T.w247121 1 (B.w199037 S') =
      (B.w199037 S ⊔ B.w199037 S') ⊔ B.T.w857491 1 (B.T.o.pow κ) := by
    simp only [v556251.w247121]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [v556251.w247121, w924590.w899563] at hm
  have w524152 : B.T.rel (B.T.w247121 1 (B.w199037 S) ⊓ B.T.w247121 1 (B.w199037 S')) (B.T.w857491 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [v556251.w247121] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨w539497, w387513⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add w539497 w387513, ENNReal.toReal_add w741615 (by simpa only [v556251.w247121] using w524152)] at hr
  have hl := w322504.w863387 (M := R) (Z.red S) (Z.red S')
  rw [w561488 Z S S', Z.w884336, Z.w884336] at hl
  simp only [v556251.v857391, v556251.w247121] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end w883580.Field.v640539
