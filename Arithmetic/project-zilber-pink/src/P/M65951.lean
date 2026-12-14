module

public import P.M27266
public import P.M83735
import P.M01327
import P.M09177
import P.M50916

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

section w092309
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem w442421 {ι κ : Type} (t : Matrix κ ι ℤ) : (w837720 K t).map (algebraMap K K') = w837720 K' t := by
  ext k i
  simp

namespace w322504.BaseChange
variable {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) {ι : Type} [Fintype ι]

private def v121985 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem w986880 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [w903916, w919496.rel, w230914, ← InfHomClass.map_inf, B.w694423]
end w322504.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem w058570.w858931 (A : w058570 K) {N : w322504.{0} K'} (B : w322504.BaseChange A.M N)
    {b : w322504.w696799 (w354531 v642603) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.v660065 N (B.v121985 Unit) b where
  w553964 := B.w694423 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.w694423 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (w142571.w849374 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id


end w092309

theorem v760493.w789077 (P : Nat.Primes) [Fact P.1.Prime] {A : w058570 ℚ} {T : v556251} {b : w530795 A.M T}
    (r : v760493 A b (ZMod P.1)) : ∃ r' : v760493 A b (w637941 P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (w637941 P)) (S : A.M.Sub κ),
      w322504.w553964 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = w322504.w553964 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.w332460 (K' := w637941 P)
  obtain ⟨a, ha⟩ := B.w677320 ⟨r.res.act, r.res.w610832⟩
  refine ⟨{ res := (r.res.w858931 B fun g => ha g Unit).v452872
            red := (B.v121985 _).comp r.red
            w884336 := fun S => (B.w694423 _ _).trans (r.w884336 S)
            w391139 := fun x c hx => congrArg (B.app Unit) (r.w391139 x c hx)
            w009409 := fun g ι _ S => (congrArg (B.app ι) (r.w009409 g ι S)).trans (ha g ι _).symm
            w099784 := fun S S' => (congrArg (B.app _) (r.w099784 S S')).trans (B.w077665 _ _)
            w738573 := fun t S => ?_ }, fun t S => B.w266793 P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.w738573 t S
  have e := B.w169061 (w837720 (ZMod P.1) t) (r.red S)
  rw [w442421] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.w986880 _ _).trans_le rel)⟩

theorem v359527.w797954 (Z : v359527) : ∃ A : v746865,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.v160903, ∀ U' ∈ A.v160903, A.w199037 ℓ (U ⊔ U') = A.w199037 ℓ U ⊔ A.w199037 ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (w637941 P)) (S : A.M.Sub κ),
      w322504.w553964 ((A.red P S).map (t.map (· ^ (P : ℕ)))) = w322504.w553964 ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.v349236 ℓ := fun ℓ => (Z.w391324 ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : v760493 Z.w554418 (D P).w546284 (w637941 P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (w637941 P)) (S : Z.w554418.M.Sub κ),
      w322504.w553964 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = w322504.w553964 (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; v760493.w789077 P (D P).w683437.some
  choose r hr using ex
  refine ⟨{
    tow058570 := Z.w554418
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).w546284.v485645 Z.rep.mass
    w174101 := fun _ => rfl
    w282760 := fun ℓ => (D ℓ).w391798 ℓ.2
    w199037 := fun ℓ => (D ℓ).w546284.w199037
    w922226 := fun _ _ => rfl
    w087250 := fun ℓ => (D ℓ).w546284.pure
    w789482 := fun ℓ => (D ℓ).w546284.w530411
    w373948 := fun ℓ => (D ℓ).w546284.comap
    w536965 := fun ℓ => (D ℓ).w546284.map
    w167406 := fun ℓ => (D ℓ).act
    w378212 := fun ℓ g _ _ S => (D ℓ).w774904 ℓ.2 g S
    w626813 := Z.w909562 D
    res := fun P => (r P).res
    red := fun P => (r P).red
    w884336 := fun P => (r P).w884336
    w391139 := fun P => (r P).w391139
    w009409 := fun P => (r P).w009409
    w099784 := fun P => (r P).w099784
    w738573 := fun P => (r P).w738573 }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact v359527.v349236.w984169 ℓ.2 (D ℓ) hx hx' a a'

end w357961
