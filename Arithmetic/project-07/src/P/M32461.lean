module

public import P.M18843
public import P.M12628
public import P.M98024
import P.M09174

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

abbrev w637941 (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (w637941 P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (w637941 P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (w637941 P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure v746865 extends w058570 ℚ where
  prod : w313321 w142571.v818032 F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', tow058570.v968609 S' ∧ w919496.v560712 S S' < ε
  pl : Nat.Primes → w877358 (M.Sub Unit)
  w174101 : ∀ ℓ, (pl ℓ).B = Set.univ
  w282760 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    v747052.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.w857491 (padicValInt ℓ q) S
  w199037 : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.tov747052.Sub ι
  w922226 : ∀ ℓ S, w199037 ℓ S = (pl ℓ).w199037 S
  w087250 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.v229830 (w199037 ℓ S) ∧ (pl ℓ).T.v857391 (w199037 ℓ S) = w322504.w553964 S
  w789482 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    w199037 ℓ (S.w530411 S' : M.Sub (ι ⊕ κ)) = (w199037 ℓ S).w530411 (w199037 ℓ S')
  w373948 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    w199037 ℓ (S ⊓ S'.v663963 (w837720 ℚ t)) = w199037 ℓ S ⊓ (w199037 ℓ S').v663963 t
  w536965 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (w199037 ℓ S).map t ≤ w199037 ℓ (S.map (w837720 ℚ t))
  w167406 : ∀ ℓ, (pl ℓ).T.w696799 (w354531 v642603)
  w378212 : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (w167406 ℓ).app g (w199037 ℓ S) = w199037 ℓ ((act.hom g).app ι S)
  w626813 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ tow058570.v160903) → S 0 = w904492.w264436 U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ v747052.Sub.v345744 (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, w492976 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => w322504.w553964 (U j)) fun i : Fin n => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (w199037 ℓ (S (i + 1)))
        (w199037 ℓ (S i) ⊔ v747052.Sub.v345744 (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (w082968 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, w058570 (w637941 P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  w884336 : ∀ P {ι} [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := (res P).M) (red P S) = w322504.w553964 S
  w391139 : ∀ P (x : w142571 v642603) a, x.v818032 → red P ((F x).step a) = ((res P).F x).step a
  w009409 : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  w099784 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.w530411 S' : M.Sub (ι ⊕ κ)) = (red P S).w530411 (red P S')
  w738573 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (w837720 _ t) ≤ red P (S.map (w837720 ℚ t)) ∧
    (res P).M.rel (red P (S.map (w837720 ℚ t))) ((red P S).map (w837720 _ t)) ≤
      (pl P).T.rel (w199037 P (S.map (w837720 ℚ t))) ((w199037 P S).map t)

namespace v746865
variable (A : v746865) {ι κ : Type} [Fintype ι] [Fintype κ]
def w884184 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.w199037 ℓ (S.map (w837720 ℚ t))) ((A.w199037 ℓ S).map t)).toReal
def v918804 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.w884184 ℓ t S
theorem w058615 (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  w694147.w614521 (L := (A.res P).M.Sub Unit) (((A.w884336 P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def w420401 (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  w560912.v470658 (L' := (A.res P).M.Sub Unit) (A.red P) (A.w884336 P) (A.w058615 P) y
def w152852 (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.tow058570.v968609 (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.tow738040.X
instance (ℓ : Nat.Primes) : MulAction (w354531 v642603) (A.X ℓ) := (A.w167406 ℓ).v670625
instance (ℓ : Nat.Primes) : IsIsometricSMul (w354531 v642603) (A.X ℓ) := ⟨(A.w167406 ℓ).w733720⟩
theorem w713460 (ℓ) (g : w354531 v642603) (n : A.X ℓ) :
    (A.pl ℓ).w907786 (g • n) = (A.pl ℓ).w907786 n ∧ g • (v887503.o : A.X ℓ) = v887503.o :=
  ⟨(A.w167406 ℓ).w907786 g n.pt.2, (A.w167406 ℓ).w823544 g⟩
theorem w391798 (ℓ : Nat.Primes) : (A.pl ℓ).T.v001542 ℓ := A.w282760 ℓ
theorem w197363 (y : A.M.F) (h : ∀ g : w354531 v642603, A.tow058570.v481252 g y = y) : y.w219048 = 0 :=
  A.tow058570.w197363 A.prod (A.dense Unit) y h
def w546284 (ℓ : Nat.Primes) : w530795 A.M (A.pl ℓ).T :=
  ⟨A.w199037 ℓ, A.w087250 ℓ, A.w789482 ℓ, A.w373948 ℓ, A.w536965 ℓ⟩
theorem w576876 (P : Nat.Primes) {x : w142571 v642603} (h : x.v818032) : A.w420401 P (A.F x) = (A.res P).F x :=
  w560912.ext (funext fun a => A.w391139 P x a h)
private theorem w654120 (ℓ) (g : w354531 v642603) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).w893878 (A.tow058570.v481252 g y) = (A.w167406 ℓ).w640331 g ((A.pl ℓ).w893878 y) := by
  have hy' : (Set.range (A.tow058570.v481252 g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).w199037 S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine v887503.ext (Subtype.ext ((A.w167406 ℓ).w786141 g (fun β => (A.pl ℓ).T.w647272 _ _ (hC _))
    ((A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 y).pt.2) ((A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 _).pt.2) ((A.pl ℓ).w255624 y hy) ?_))
  simp only [(A.w167406 ℓ).w857491 g _ _ (hC _)]
  simpa only [← A.w922226, A.w378212, w058570.w372066] using (A.pl ℓ).w255624 _ hy'
theorem w504797 (ℓ) (g : w354531 v642603) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).v885041 (A.tow058570.v481252 g y) = g • (A.pl ℓ).v885041 y ∧
    (A.pl ℓ).b (A.tow058570.v481252 g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).w635701 _ ((A.w167406 ℓ).w733720 g) (A.tow058570.v481252 g)
    (A.tow058570.w342734 g).continuous (A.tow058570.w527087 g)
    (fun y => by rw [w560912.w219048, w560912.w219048, A.tow058570.w882102, A.tow058570.w136304])
    fun _ hy => A.w654120 ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end v746865

end w357961
