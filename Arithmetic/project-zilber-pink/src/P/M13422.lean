module
public import P.M14729
public import P.M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {n : ℕ}

abbrev w239076 (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def v957874 (l : Fin 3 → K) : w239076 K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def w340779 (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : w239076 K := ∏ r, v957874 (g r) ^ m r
def v454453 (K : Type) [Field K] (m : Fin 3 → ℕ) : w239076 K := ∏ r, MvPolynomial.X r ^ m r
def w844356 {ι : Type} (f : ι → w239076 K) (n : ℕ) : Matrix (v174850 n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem w814532 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : w491520 g n = w844356 (fun m : v174850 n => w340779 g m.1) n := rfl

theorem w122900 (m : v174850 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem w011656 (m : Fin 3 → ℕ) : v454453 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [v454453, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem w233837 (l : Fin 3 → K) : (v957874 l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem w955556 (l : Fin 3 → K) (j : ℕ) : (v957874 l ^ j).IsHomogeneous j := by simpa using (w233837 l).pow j

theorem w020630 (g : Matrix (Fin 3) (Fin 3) K) (m : v174850 n) : (w340779 g m.1).IsHomogeneous n := by
  simpa [w340779, Fin.sum_univ_three, w122900 m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => w955556 (g r) (m.1 r)

private def w989660 (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : v174850 n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem w521575 {F : w239076 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : v174850 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • v454453 K m.1 := by
  ext d
  simp only [w011656, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (w989660 d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [w989660, ← h]))]
    simp [w989660]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem w158208 (T : w239076 K →ₗ[K] K) {F : w239076 K} (hF : F.IsHomogeneous n) :
    ∑ m : v174850 n, T (v454453 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [w521575 hF]
  simp [map_sum, mul_comm]

theorem w270506 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (v454453 K m) = ∏ r, f r ^ m r := by simp [v454453, map_prod, _root_.map_pow]

theorem w482901 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => v957874 (γ r)) (v957874 l) = v957874 (Matrix.vecMul l γ) := by
  simp [v957874, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem w522675 (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => v957874 (γ r)) (w340779 g a) = w340779 (g * γ) a := by
  simp only [w340779, map_prod, _root_.map_pow, w482901]; rfl

theorem w050379 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : w491520 (g * γ) n = w491520 γ n * w491520 g n := by
  ext m m'
  rw [Matrix.mul_apply, w814532, w844356, ← w522675, w521575 (w020630 g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, w270506, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem w954805 (n : ℕ) : w491520 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [w814532, w844356, show w340779 1 m'.1 = v454453 K m'.1 by simp [w340779, v454453, v957874, Matrix.one_apply],
    w011656, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem w759455 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    v663963 (w491520 g n) (⊥ : M.Sub (v174850 n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : v089970 M.W (w491520 g⁻¹ n) (v089970 M.W (w491520 g n) y) = y := by
    rw [w240270, ← w050379, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), w954805, w115685]; rfl
  simpa [show v089970 M.W (w491520 g n) y = 0 from hy] using h.symm

theorem w049194 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : v174850 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := w122900 m
    simp
    omega
  · have := w122900 m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem w386124 (n : ℕ) : (Fintype.card (v174850 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using w049194 (fun _ => (1 : ℝ)) n

theorem w701062 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R)
    (hn : 2 * R ≤ n + 1) :
    w553964 (⊤ : M.Sub (v174850 n)) - w553964 (w661994 g z R n) = (n + 1) * w418327 z R - w287016 z R := by
  rw [show w661994 g z R n = (w264436 fun m : v174850 n => z.step (R - m.1 0)).map (w491520 g n) from rfl,
    w042289.w669972 (w759455 hg n), w918782, w038050, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    w049194 (fun j => M.v296260 - w553964 (z.step (R - j))) n]
  exact_mod_cast w683273 hz (q := n + 1) hn

end w097391
end w357961.w080701
