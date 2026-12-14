module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.w250134

abbrev w274735 (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def v978183 (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem w219600 [Fact p.Prime] (a b : R) : (p : R) * v978183 p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, v978183]
  ring

theorem w339130 (f : R →+* S) (a b : R) : f (v978183 p a b) = v978183 p (f a) (f b) := by
  simp [v978183, map_sum]

theorem w774755 (a b : R) : v978183 p a b = v978183 p b a := by
  unfold v978183
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem w087154 (a : R) : v978183 p 0 a = 0 := by
  rw [v978183, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem w770523 (a : R) : v978183 p a 0 = 0 := by
  rw [v978183, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace w274735
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def w198492 (a b : R) : w274735 p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* w274735 p R := WittVector.truncate 2

def w038842 : w274735 p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : w274735 p R).coeff 0 = 1
    rw [← map_one (WittVector.truncate (p := p) (R := R) 2), WittVector.coeff_truncate]
    simp
  map_mul' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x * WittVector.truncate 2 y).coeff 0 = _
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.mul_coeff_zero x y
  map_zero' := TruncatedWittVector.coeff_zero p 2 R 0
  map_add' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x + WittVector.truncate 2 y).coeff 0 = _
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.add_coeff_zero x y

def w934332 (u : w274735 p R) : R := u.coeff 1

def w011960 (a : R) : w274735 p R := w198492 0 a

def w742607 (a : R) : w274735 p R := w198492 a 0

private theorem w768657 (u : w274735 p R) : w038842 u = u.coeff 0 := rfl

@[simp] theorem w645122 (a b : R) : w038842 (w198492 a b : w274735 p R) = a := by
  rw [w768657, w198492, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem w328889 (a b : R) : w934332 (w198492 a b : w274735 p R) = b := by
  rw [w934332, w198492, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem w135887 (a : R) : w038842 (w011960 a : w274735 p R) = 0 := w645122 _ _

omit [Fact p.Prime] in
@[simp] theorem w500696 (a : R) : w934332 (w011960 a : w274735 p R) = a := w328889 _ _

@[simp] theorem w953984 (a : R) : w038842 (w742607 a : w274735 p R) = a := w645122 _ _

omit [Fact p.Prime] in
@[simp] theorem w001696 (a : R) : w934332 (w742607 a : w274735 p R) = 0 := w328889 _ _

@[simp] theorem w961327 (w : WittVector p R) : w038842 (trunc w) = w.coeff 0 := by
  rw [w768657, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem w446709 (w : WittVector p R) : w934332 (trunc w) = w.coeff 1 := by
  rw [w934332, trunc, WittVector.coeff_truncate]
  rfl

theorem w493805 {u v : w274735 p R} (h₀ : w038842 u = w038842 v) (h₁ : w934332 u = w934332 v) : u = v := by
  rw [w768657, w768657] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem w441189 : w934332 (0 : w274735 p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem w597850 : w934332 (1 : w274735 p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), w446709]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem w309400 {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem w066609 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + v978183 p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [w309400, w309400, w309400, WittVector.add_coeff_zero] at h
  rw [mul_add, w219600]
  linear_combination h

private theorem w108344 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [w309400, w309400, w309400, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem w750599 (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem w547322 (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + v978183 p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := w750599 x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, w066609]
  simp only [WittVector.map_coeff, map_add, w339130]

private theorem w175858 (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := w750599 x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, w108344]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem w815689 (u v : w274735 p R) :
    w934332 (u + v) = w934332 u + w934332 v + v978183 p (w038842 u) (w038842 v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [w446709, w961327, w547322]

theorem w777096 (u v : w274735 p R) : w934332 (u * v) =
    w038842 u ^ p * w934332 v + w038842 v ^ p * w934332 u + p * (w934332 u * w934332 v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [w446709, w961327, w175858]

theorem w576786 [CharP R p] (u v : w274735 p R) :
    w934332 (u * v) = w038842 u ^ p * w934332 v + w038842 v ^ p * w934332 u := by
  simp [w777096]

end w274735
end w439130.w250134
