import P.M06006

noncomputable section
namespace w439130.v240138.w926867
open Polynomial Module Algebra IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem w365804 (x y : L) (G : K[X][Y]) :
    aevalAeval x y G = (G.map (aeval x).toRingHom).eval y := by
  induction G using Polynomial.induction_on with
  | C a => simp [aevalAeval]
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a _ => simp [aevalAeval]

theorem v994837 (c : w289150 K L m) (G : K[X][Y]) : c.val G = (G.map (aeval c.φ).toRingHom).eval c.z :=
  w365804 _ _ _

theorem w329660 (c : w289150 K L m) (q : K[X]) : c.val (Polynomial.C q) = aeval c.φ q := by
  simp [v994837]

theorem w880652 {R : Subring K} {s : Set L} {φ : L} (hφ : φ ∈ s) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ gen R s := by
  rw [aeval_eq_sum_range]
  exact Subring.sum_mem _ fun n _ => by
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ (w394308 (hp n)) (Subring.pow_mem _ (w551681 hφ) _)

theorem w510790 {R : Subring K} (c : w289150 K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ c.ring R := by
  rw [v994837, eval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ (w551681 (by simp)) _)
  rw [coeff_map]
  exact w880652 (by simp) (hp i)

variable [CharZero K]

theorem w800777 {f : L} (B : PowerBasis K⟮f⟯ L) [FiniteDimensional K⟮f⟯ L] (R : Subring K)
    (c : w289150 K L m) (hφ : c.φ = f) (hz : c.z = B.gen)
    (hD : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R)
    (hM : ∀ i j : Fin B.dim, ((trace K⟮f⟯ L (B.gen ^ (i : ℕ) * B.gen ^ (j : ℕ)) : K⟮f⟯) : L) ∈ gen R {f})
    {y : L} (hy : ∀ i : Fin B.dim, ((trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) :
    y ∈ c.ring R := by
  have h1 := w375386 B (gen R {f}) hM hy
  have h2 : Subring.closure ((gen R {f} : Set L) ∪ {B.gen}) ≤ c.ring R := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact w095858 le_rfl (by simp [hφ]) hx
    · rw [Set.mem_singleton_iff] at hx
      exact w551681 (by simp [hz, hx])
  have h0 : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L) ≠ 0 := by
    simpa using discr_not_zero_of_basis K⟮f⟯ B.basis
  have := Subring.mul_mem _ hD (h2 h1)
  rwa [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at this

end w439130.v240138.w926867
