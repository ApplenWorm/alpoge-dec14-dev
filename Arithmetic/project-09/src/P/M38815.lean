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
  simp only [w324956, v957874, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem w360235 (H : Matrix (Fin 3) (Fin 3) K) (F : w239076 K) (d : ℕ) :
    ((w324956 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [w324956, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, w324956, MvPolynomial.aeval_X, ← w324956, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev w007973 (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def w315165 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → w239076 K) : Matrix (w007973 q) ι K := fun a j =>
  ((w324956 H (f j)).coeff a.1).coeff a.2
def w010273 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (w007973 q) (v174850 n) K := w315165 H q fun m => v454453 K m.1

theorem w373598 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → w239076 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : w010273 H q n * w844356 f n = w315165 H q f := by
  ext a j
  exact w158208 (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (w324956 H).toLinearMap) (hf j)

def w582376 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (w007973 q) :=
  w042289.w498900 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : w007973 q)) fun d => A (d + 1)

theorem w821758 {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (w582376 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := w042289.w410740 _

theorem w667788 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    w224881 (w582376 q A) = ∑ d ∈ Finset.range q, w224881 (A (d + 1)) := by
  rw [w582376, w462826 Function.bijective_id, Finset.sum_range fun d => w224881 (A (d + 1))]

theorem w239054 {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, w582376 q (A v) = w582376 q fun e => ⨅ v, A v e :=
  w998530 fun _ => by simp only [w042289.v048871, w821758]; exact forall_comm

theorem w810630 {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : w239076 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (w324956 H (v957874 l ^ j * F)).coeff d = w881701 g 0 ^ j * f := by
  have e : w324956 H (v957874 l) = C (w881701 g 0) * C (C c) * X := by
    simp only [w884831, hl, w881701, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (w360235 H F (d - j))
    exact v522024.w570408 (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem w938738 {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (w661994 g z R n).map (w010273 H q n) ≤ w582376 q (v522024.v347674 g' fun j => z.step (R - j)) := by
  rw [w661994, v747052.Sub.v708928, w814532, w373598 H q (w020630 g)]
  rintro _ ⟨x, hx, rfl⟩
  refine w821758.2 fun d => ?_
  have e : (fun i => v089970 M.W (w315165 H q fun m : v174850 n => w340779 g m.1) x ⟨d, i⟩) =
      ∑ m : v174850 n, v522024.v821038 (d + 1) ((w324956 H (w340779 g m.1)).coeff d) (x m) := by
    funext i
    rw [w830422, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := w810630 hl (m.1 0) (v957874 (g 1) ^ m.1 1 * v957874 (g 2) ^ m.1 2) d
  rw [w340779, Fin.prod_univ_three, mul_assoc, e]
  refine v522024.w629689 hg' _ (fun r hr => z.anti ?_ ((w380618 _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end w097391
end w357961.w080701
