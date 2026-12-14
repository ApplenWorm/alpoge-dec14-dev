import P.M70428
import P.M88240
import P.M49735

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961

theorem w208575 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def v416033 {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem w036503 {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [w322504.w903916, w919496.rel, w322504.w230914, ← InfHomClass.map_inf, B.w694423]

variable [Algebra.IsAlgebraic K K']

theorem w858931 (A : w058570 K) {N : w322504.{0} K'} (B : w322504.BaseChange A.M N)
    {b : w322504.w696799 (w354531 v642603) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.v660065 N (v416033 B Unit) b where
  w553964 := B.w694423 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.w694423 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (w142571.w849374 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem w455497 [Fintype K] {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    w322504.w553964 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = w322504.w553964 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := w898840.w693740 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (w898840.v598649 b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [w208575]

theorem w074383 [Fintype K] {A : w058570 ℚ} {T : v556251} {b : w530795 A.M T} (r : v760493 A b K) :
    ∃ r' : v760493 A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      w322504.w553964 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        w322504.w553964 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.w332460 (K' := K')
  obtain ⟨a, ha⟩ := B.w677320 ⟨r.res.act, r.res.w610832⟩
  refine ⟨{ res := (w858931 r.res B fun g => ha g Unit).v452872
            red := (v416033 B _).comp r.red
            w884336 := fun S => (B.w694423 _ _).trans (r.w884336 S)
            w391139 := fun x c hx => congrArg (B.app Unit) (r.w391139 x c hx)
            w009409 := fun g ι _ S => (congrArg (B.app ι) (r.w009409 g ι S)).trans (ha g ι _).symm
            w099784 := fun S S' => (congrArg (B.app _) (r.w099784 S S')).trans (B.w077665 _ _)
            w738573 := fun t S => ?_ }, fun t S => w455497 B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.w738573 t S
  have e := B.w169061 (w837720 K t) (r.red S)
  rw [w891203] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((w036503 B _ _).trans_le rel)⟩

end w439130.w906888
