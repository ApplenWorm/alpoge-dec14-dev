import P.M04220

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w903466 w439130.w906888 w439130.w906888.w682013

namespace w567400

theorem w740316 (A : v166225) (q : Nat.Primes) (n : A.X q) : A.B.w689796 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [w585747.w689796, A.B.w922226, (A.v132842 q).w422231, v556251.w753899 n.pt.2]

theorem w349116 (A : v166225) (q : Nat.Primes) {n : A.X q} (hn : (A.v132842 q).w907786 n = 0) :
    A.B.w689796 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at top
  rw [w585747.w689796, A.B.w922226, (A.v132842 q).w557385, top]
  exact mul_eq_zero_of_right _ hn

theorem w723922 (A : v166225) (q : Nat.Primes) (n : A.X q) : w653858 A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [w653858, w740316 A q n, mul_zero, add_zero]
  exact A.w978364

theorem w521193 (A : v166225) (q : Nat.Primes) {n : A.X q} (hn : (A.v132842 q).w907786 n = 0) :
    w653858 A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [w653858, w349116 A q hn, mul_zero, add_zero]
  exact A.w379882

theorem w395773 (A : v166225) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.v132842 q).w907786 n = 0)
    (hy : A.w152852 y) : A.w781854 q n y = -∫ a, w653858 A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.w689796 q (y.step a) n :=
    (w560912.w517048 hy.1 (fun S => A.B.w689796 q S n) (w740316 A q n) (w349116 A q hn)).const_mul _
  have w741401 : (A.v132842 q).b y n = ∫ a, A.B.w689796 q (y.step a) n := by
    simp only [(A.v132842 q).w832949 y hy.1 n hn, w585747.w689796, A.B.w922226]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.w788067 hy
  simp only [v166225.w781854, v166225.D, w653858, w741401]
  rw [integral_add hd hb, integral_const_mul]
  simp only [v166225.v957260]
  ring

theorem w954041 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end w567400

open w567400 in
theorem w783720 : w567400 := by
  intro A q n y R hn hy hR
  rw [w395773 A q hn hy,
    hR.w266065 (w653858 A q n) (w723922 A q n) (w521193 A q hn),
    w954041 R fun a => w653858 A q n (y.step a)]

end w439130.w906888.w682013.v992012
