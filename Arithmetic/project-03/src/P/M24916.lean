module

public import P.M45441
import P.M60539
import P.M18360

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w982506
open w904492 v747052.Sub
variable {k : ℕ}

abbrev w775258 (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem w160833 (R : Fin k → ℕ) : Fintype.card (w775258 R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (w775258 R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * w741098 (w858857 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : w322504.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (w775258 R) := w264436 fun i => (z i.1).step (R i.1 - i.2)

theorem w560340 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    w837720 K (trunc ℤ q e * w741098 g.adjugate e) = w194193 (w837720 K g) q e := by
  have inv : w741098 g.adjugate e * w741098 g e = 1 := by
    rw [← w582074, Matrix.mul_adjugate, hg, one_smul, w593872]
  have w814961 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), w902598 _ g] at w814961
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [w194193, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv w814961).symm)

variable (D : v999155 M k) {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem w867664 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (one : ∀ v, (w858857 v).det = 1) (e : ℕ) :
    w837720 K (co w858857 D.R e) = Matrix.of fun i j => w194193 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← w560340 (one i.1)]
  rfl

theorem w344192 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (one : ∀ v, (w858857 v).det = 1) (e : ℕ) :
    D.w915440 e = (lam D.z D.R).v663963 (w837720 K (co w858857 D.R e)) := by
  refine w998530 fun x => ?_
  simp only [D.w086221, w867664 D hg one, w322504.w487361, v205885, w022620, lam, w380618, Sigma.forall]
  rfl

theorem w027688 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (one : ∀ v, (w858857 v).det = 1) {e : ℕ} (he : 2 * D.w492462 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (w837720 K (co w858857 D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.w492462, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [w867664 D hg one]
  exact (v175771 D.g D.det D.w560302 (fun v => 2 * D.R v) e).1
end Field

theorem w675945 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have w356441 : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem w978160 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact w675945 ih ha hb i

theorem w924381 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |w741098 g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := w978160 (w978160 one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open v746865 hiding X
variable {A : v746865} (E : w494126 A k)

theorem w639017 (v : Fin k) (i j : Fin 2) : |E.w858857 v i j| ≤ E.H := by
  have le : (E.w858857 v i j).natAbs ≤ v232916 (E.w858857 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.w858857 v = 0 := by
    ext i j
    simpa [h] using w639017 E v i j
  simpa [zero] using E.one v

theorem w111518 (e : ℕ) : w027489 (w837720 ℚ (co E.w858857 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.w858857 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using w639017 E v _ _
  have int : |co E.w858857 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using w924381 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem w621608 : A.v968609 (lam E.z E.R) := w739496 fun i => (E.fin i.1).2 _

theorem w169860 (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.w420401 P (E.z v)) E.R := w445812 P _

theorem w988747 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem w426952 (d : v622112 A) (ν : v001272 A) : d.w733565 ν (lam E.z E.R) = ∑ v, -d.w664959 ν (E.z v) := by
  rw [lam, d.w931814 ν fun i : w775258 E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.w431786 ν (E.fin v) (E.int v), neg_neg, w988747 _ fun a => d.w733565 ν ((E.z v).step a),
    Finset.sum_range]

end w982506
end w357961
