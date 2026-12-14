module

public import P.M24916
import P.M60539

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w272062
open w904492 v747052.Sub
variable {k : ℕ}

def w017790 (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => w165934 (X ^ (p.2 : ℕ)) e e' r p.1

def w274163 (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, w881701 (w858857 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w762701 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((v747052.Sub.v361912 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (w051120 K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, w051120]
  refine le_antisymm (v747052.Sub.w122697.2 ?_) (iSup_le fun j => ?_)
  · rw [w198665]
    refine w730841 _ _ (w220172 K ι J) fun j => v747052.Sub.w122697.1 ?_
    rw [v747052.Sub.v708928, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← v747052.Sub.v708928]
    exact v747052.Sub.v146988 _ (w911958 S j)
variable (D : v999155 M k) {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem w179386 (e e' : ℕ) :
    D.w643321 e e' = (v747052.Sub.v361912 fun _ : Fin (e' - e + 1) => D.w915440 e).map (w837720 K (w017790 e e')) := by
  rw [v999155.w643321, ← w762701]
  congr 1
  ext
  simp [w017790, w165934, ← pow_add, coeff_X_pow, apply_ite]
theorem w837891 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (e e' : ℕ) :
    w837720 K (w165934 (w274163 w858857 D.R) e e') = w165934 D.w524508 e e' := by
  have h : (w274163 w858857 D.R).map (Int.castRingHom K) = D.w524508 := by
    simp [w274163, v999155.w524508, w881701, Polynomial.map_prod, hg]
  ext r i
  simp only [w837720, Matrix.map_apply, w165934, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem w844250 [Infinite K] (hg : ∀ v, D.g v = w837720 K (w858857 v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.w492462) :
    (D.v565840.v892529 (p.1, p.2)).step (D.w492462 - j) =
      (((v747052.Sub.v361912 fun _ => D.w915440 (j + 1)).map (w837720 K (w017790 (j + 1) (j + 1 + 2 * D.w492462)))).v663963
        (w837720 K (w165934 (w274163 w858857 D.R) (j + 1) (j + 1 + 2 * D.w492462)))).map
          (w837720 K (w781849 p (j + 1))) := by
  have he : w781849 ((p.1 : K), (p.2 : K)) (j + 1) = w837720 K (w781849 p (j + 1)) := by
    ext; simp [w781849]
  have hi : D.v498322 (D.w492462 - j) = j + 1 := by
    rw [v999155.v498322, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.w567093, hi, D.w515711 _ hp, v999155.w977455,
    min_eq_left (by omega), w179386, w837891 D hg, he]
end Field

theorem w596688 (e e' : ℕ) : w027489 (w837720 ℚ (w017790 e e')) 1 := by
  intro r c
  simp only [w837720, Matrix.map_apply, w017790, w165934, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem w882898 (p : ℤ × ℤ) (j : ℕ) :
    w027489 (w837720 ℚ (w781849 p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [w837720, Matrix.map_apply, w781849]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : v746865} (E : v746865.w494126 A k)

theorem w150236 (i : ℕ) :
    |(w274163 E.w858857 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.w492462) := by
  have hH : ∀ v a b, |E.w858857 v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.w858857 v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, w881701 (E.w858857 v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact w982506.w978160 ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem w214082 (e e' : ℕ) :
    w027489 (w837720 ℚ (w165934 (w274163 E.w858857 E.R) e e')) ((2 * E.H) ^ (2 * E.w492462)) := by
  intro r c
  simp only [w837720, Matrix.map_apply, w165934, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast w150236 E _
  · simp
end w272062
end w357961
