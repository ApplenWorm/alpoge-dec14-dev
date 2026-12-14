module
public import P.M13422
public import P.M48699
public import P.M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {n : ℕ}

def w324956 (H : Matrix (Fin 3) (Fin 3) K) : w239076 K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem w884831 (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : w324956 H (v957874 l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [w324956, v957874, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem w648683 {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem w360235 (H : Matrix (Fin 3) (Fin 3) K) (F : w239076 K) (d : ℕ) :
    ((w324956 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [w324956, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine w648683 hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [w324956]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev w007973 (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def w315165 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → w239076 K) : Matrix (w007973 q) ι K := fun a j =>
  ((w324956 H (f j)).coeff a.1).coeff a.2
def w010273 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (w007973 q) (v174850 n) K := w315165 H q fun m => v454453 K m.1

theorem w373598 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → w239076 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : w010273 H q n * w844356 f n = w315165 H q f := by
  ext a j
  conv_rhs => rw [w315165, w521575 (hf j)]
  simp only [Matrix.mul_apply, w010273, w315165, w844356, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def w582376 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (w007973 q) :=
  w042289.w498900 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : w007973 q)) fun d => A (d + 1)

theorem w821758 {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (w582376 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  w042289.w410740 _

theorem w667788 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    w224881 (w582376 q A) = ∑ d ∈ Finset.range q, w224881 (A (d + 1)) := by
  rw [w582376, w462826 (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : w007973 q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => w224881 (A (d + 1))) q

theorem w239054 {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, w582376 q (A v) = w582376 q fun e => ⨅ v, A v e := by
  simp only [w582376, w042289.w498900, w322504.v693648]; exact iInf_comm

theorem w810630 {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : w239076 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (w324956 H (v957874 l ^ j * F)).coeff d = w881701 g 0 ^ j * f := by
  have w745081 : w324956 H (v957874 l) = X * C (C c * w881701 g 0) := by
    rw [w884831, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, w745081, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with w080892
  · refine ⟨C (c ^ j) * (w324956 H F).coeff (d - j), v522024.w570408 ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := w360235 H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem w938738 {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (w661994 g z R n).map (w010273 H q n) ≤ w582376 q (v522024.v347674 g' fun j => z.step (R - j)) := by
  rw [w661994, v747052.Sub.v708928, w814532, w373598 H q fun m => w020630 g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (w380618 _ x).1 hx
  have hsum : v089970 M.W (w315165 H q fun m : v174850 n => w340779 g m.1) x =
      ∑ m, fun a => w315165 H q (fun m : v174850 n => w340779 g m.1) a m • x m := by
    funext a; rw [w830422, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => w821758.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := w810630 hl (m.1 0) (v957874 (g 1) ^ m.1 1 * v957874 (g 2) ^ m.1 2) d
  have w573381 : (fun i : Fin (d + 1) => w315165 H q (fun m : v174850 n => w340779 g m.1) ⟨d, i⟩ m • x m) =
      v522024.v821038 ((d : ℕ) + 1) (w881701 g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [w315165, v522024.v821038, w340779, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [w573381]
  refine v522024.w629689 hg' _ (fun r hr => v747052.Sub.v186788.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end w097391
end w357961.w080701
