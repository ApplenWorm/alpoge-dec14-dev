module
public import P.M57245

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem w161747 {x : L} (hx : Transcendental w091031 (R.v711957 x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := w137260 hx hc hW
  have hxW : x ∈ R.W := w800039.mpr (w091378 hx).le
  have hd' : ∀ p : R.w946951[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (w643550 hxW _).1 hd
  have w804725 : (aeval x b)⁻¹ ∈ R.W := w800039.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem w804725 2) (sub_mem (mul_mem (w643550 hxW b).1 (hd' a))
    (mul_mem (w643550 hxW a).1 (hd' b)))

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
private theorem w101840 (m : ℕ) : (m : L) ∈ R.W ∧ R.v711957 (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, w508530, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem w012146.w771844 {x y : L} {n : ℕ} (h : R.w012146 x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : w903725 w091031 (R.v711957 x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have w254762 := h.w712338.transcendental
  have w072924 : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, w198414, hgy⟩ := h.w454350 (pow_mem hy n)
  have w172722 : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have w375690 : ∀ j, d (g j : L) ∈ R.W := fun j => w161747 w254762 d hd (g j).2 (w198414 j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d w172722
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := w091031⟮R.v711957 x⟯
  let gb : Fin n → K := fun j => ⟨R.v711957 (g j), w840009 w254762 (g j).2⟩
  have hgb : ∀ j, algebraMap K w084172 (gb j) = R.v711957 (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have w723505 : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have w944467 : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have w310528 : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (w198414 j) (w072924 j)
  have w312585 : aeval (R.v711957 y) G = 0 := by
    have h0 : R.v711957 (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← w172722, sub_self, w466770]
    rw [w423410 (w072924 n) (R.W.sum_mem fun j _ => w310528 j), w953031,
      w540089 fun j _ => w310528 j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [w307955 (w198414 j) (w072924 j), w953031]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K w084172 := Module.Finite.of_basis b
  have hint : IsIntegral K (R.v711957 y) := .of_finite K _
  have htop : K⟮R.v711957 y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.v711957 (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.v711957 y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.v711957 (y ^ (j : ℕ)) ∈ K⟮R.v711957 y⟯
      rw [w953031]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have w159613 : (minpoly K (R.v711957 y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have w453590 : G = minpoly K (R.v711957 y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) w723505 (minpoly.dvd K _ w312585) (w944467.trans w159613.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [w453590]
    exact Algebra.IsSeparable.isSeparable K (R.v711957 y)
  have w197245 : aeval (R.v711957 y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero w312585
  have w220495 : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (w198414 j) (w101840 _).1) (w072924 _)
  have w233559 : R.v711957 u = aeval (R.v711957 y) (derivative G) := by
    rw [hu, w423410 (mul_mem (w101840 n).1 (w072924 _)) (R.W.sum_mem fun j _ => w220495 j),
      w307955 (w101840 n).1 (w072924 _), (w101840 n).2, w953031,
      w540089 fun j _ => w220495 j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w307955 (mul_mem (w198414 j) (w101840 _).1) (w072924 _),
      w307955 (w198414 j) (w101840 _).1, (w101840 _).2, w953031]
  have hu1 : R.v055553 u = 1 := w275686.mp (w233559 ▸ w197245)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (w072924 _) (w375690 j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (w690201 hS hu1).1
  obtain ⟨c, w673740, rfl⟩ := h.w454350 hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (w673740 j) (mul_mem (w101840 _).1 (mul_mem (w072924 _) hdy)))
    (mul_mem (w072924 _) (w161747 w254762 d hd (c j).2 (w673740 j)))

end v760493

end w439130.w250134
