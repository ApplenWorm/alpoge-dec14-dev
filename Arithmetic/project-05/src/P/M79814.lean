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

def w274163 (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, w881701 (w858857 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w762701 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((v747052.Sub.v361912 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : v089970 M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, v089970 M.W (t j) fun i => x (i, j) := by
      funext r
      simp [w830422, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, v089462.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (w051120 K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, w051120]
    rw [block, ← v747052.Sub.v708928]
    exact v747052.Sub.v146988 _ (w911958 S j)

variable (D : v999155 M k) {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem w179386 (e e' : ℕ) :
    D.w643321 e e' = (v747052.Sub.v361912 fun _ : Fin (e' - e + 1) => D.w915440 e).map (w837720 K (w017790 e e')) := by
  rw [v999155.w643321, ← w762701]
  congr 1
  ext r p
  simpa [w017790] using (congrFun₂ (w095231 (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem w837891 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (e e' : ℕ) :
    w837720 K (w165934 (w274163 w858857 D.R) e e') = w165934 D.w524508 e e' := by
  refine (w095231 (Int.castRingHom K) _ e e').trans (congrArg (w165934 · e e') ?_)
  simp [w274163, v999155.w524508, w881701, hg, Polynomial.map_prod]

theorem w844250 [Infinite K] (hg : ∀ v, D.g v = w837720 K (w858857 v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.w492462) :
    (D.v565840.v892529 (p.1, p.2)).step (D.w492462 - j) =
      (((v747052.Sub.v361912 fun _ => D.w915440 (j + 1)).map (w837720 K (w017790 (j + 1) (j + 1 + 2 * D.w492462)))).v663963
        (w837720 K (w165934 (w274163 w858857 D.R) (j + 1) (j + 1 + 2 * D.w492462)))).map (w837720 K (w781849 p (j + 1))) := by
  have idx : D.v498322 (D.w492462 - j) = j + 1 := by
    rw [v999155.v498322, show (D.w492462 - j : ℝ) = ((D.w492462 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.w567093, idx, D.w515711 _ hp, v999155.w977455, min_eq_left (by omega), ← w179386, w837891 D hg]
  exact congrArg (v747052.Sub.map · _) (w805920 (Int.castRingHom K) p _).symm
end Field

theorem w596688 (e e' : ℕ) : w027489 (w837720 ℚ (w017790 e e')) 1 := by
  intro r p
  simp only [w017790, w165934, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem w882898 (p : ℤ × ℤ) (j : ℕ) :
    w027489 (w837720 ℚ (w781849 p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (w781849 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [w781849, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : v746865} (E : v746865.w494126 A k)

theorem w150236 (i : ℕ) : |(w274163 E.w858857 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.w492462) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, w881701 (E.w858857 v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s w573381 ih =>
      intro i
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381, mul_comm, mul_add, add_comm, pow_add]
      exact w982506.w978160 ih (w982506.w639017 E v 0 0) (w982506.w639017 E v 0 1) _ i
  exact part Finset.univ i

theorem w214082 (e e' : ℕ) :
    w027489 (w837720 ℚ (w165934 (w274163 E.w858857 E.R) e e')) ((2 * E.H) ^ (2 * E.w492462)) := by
  intro r i
  have int : |w165934 (w274163 E.w858857 E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.w492462) := by
    rw [w165934, coeff_mul_X_pow']
    split_ifs
    · exact w150236 E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end w272062
end w357961
