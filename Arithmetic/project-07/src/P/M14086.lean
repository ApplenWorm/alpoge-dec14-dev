module
public import P.M14444

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic Polynomial
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime]

private theorem w798082 :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]

private theorem w940709 {x : ℂ} (hx : x ∈ w012249 p) :
    IsIntegral ℤ x := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
    ⟨X ^ p - C 1, monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero,
      by simp [w798082]⟩
  have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hζ)
  exact hle hx

private theorem w402585 {d : ℂ} (hd : d ∈ w012249 p) (h0 : d ≠ 0) :
    ∃ w ∈ w012249 p, ∃ m : ℕ, 0 < m ∧ d * w = m := by
  have hi := w940709 hd
  have hc : (minpoly ℤ d).coeff 0 ≠ 0 := by
    intro hc
    have h1 := minpoly.coeff_zero_ne_zero (hi.tower_top (A := ℚ)) h0
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, coeff_map, hc, map_zero] at h1
    exact h1 rfl
  have hw₀ : -aeval d (minpoly ℤ d).divX ∈ w012249 p := by
    refine neg_mem ?_
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem hd i) _
  have w959680 : d * -aeval d (minpoly ℤ d).divX = ((minpoly ℤ d).coeff 0 : ℂ) := by
    have h1 := congrArg (aeval d) (divX_mul_X_add (minpoly ℤ d))
    rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast] at h1
    linear_combination -h1
  refine ⟨-aeval d (minpoly ℤ d).divX * (minpoly ℤ d).coeff 0,
    mul_mem hw₀ (intCast_mem _ _), ((minpoly ℤ d).coeff 0).natAbs ^ 2,
    pow_pos (Int.natAbs_pos.mpr hc) 2, ?_⟩
  have hz : ((((minpoly ℤ d).coeff 0).natAbs ^ 2 : ℕ) : ℤ) =
      (minpoly ℤ d).coeff 0 * (minpoly ℤ d).coeff 0 := by
    rw [Nat.cast_pow, Int.natAbs_sq, sq]
  rw [← mul_assoc, w959680, ← Int.cast_mul, ← hz, Int.cast_natCast]

private theorem w552734 {r : ℕ} (β : Fin r → ℕ → ℂ) :
    ∃ (d : ℕ) (S : Fin d → Fin r) (L : Fin d → ℕ),
      (Matrix.of fun a b => β (S a) (L b)).det ≠ 0 ∧ ∀ i k,
        β i k = ∑ a, ∑ b, β i (L b) * (Matrix.of fun a b => β (S a) (L b))⁻¹ b a * β (S a) k := by
  classical
  let P : ℕ → Prop := fun d => ∃ (S : Fin d → Fin r) (L : Fin d → ℕ),
    (Matrix.of fun a b => β (S a) (L b)).det ≠ 0
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  obtain ⟨S, L, w557112⟩ : P (Nat.findGreatest P r) := Nat.findGreatest_spec (Nat.zero_le r) hP0
  have hmax : ¬ P (Nat.findGreatest P r + 1) := by
    by_cases hdr : Nat.findGreatest P r + 1 ≤ r
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hdr
    · rintro ⟨S', L', h'⟩
      have hni : ¬ Function.Injective S' := fun hinj => by
        have := Fintype.card_le_of_injective S' hinj
        simp only [Fintype.card_fin] at this
        exact hdr this
      obtain ⟨a, a', heq, w713276⟩ := Function.not_injective_iff.mp hni
      exact h' (Matrix.det_zero_of_row_eq w713276 (funext fun b => by simp [heq]))
  refine ⟨_, S, L, w557112, fun i k => ?_⟩
  set M : Matrix (Fin (Nat.findGreatest P r)) (Fin (Nat.findGreatest P r)) ℂ :=
    Matrix.of fun a b => β (S a) (L b) with hM
  have hz : (Matrix.of fun a b : Fin (Nat.findGreatest P r) ⊕ Fin 1 =>
      β (Sum.elim S (fun _ => i) a) (Sum.elim L (fun _ => k) b)).det = 0 := by
    by_contra w713276
    refine hmax ⟨Sum.elim S (fun _ => i) ∘ finSumFinEquiv.symm,
      Sum.elim L (fun _ => k) ∘ finSumFinEquiv.symm, ?_⟩
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm] at w713276
    exact w713276
  have w465220 : (Matrix.of fun a b : Fin (Nat.findGreatest P r) ⊕ Fin 1 =>
      β (Sum.elim S (fun _ => i) a) (Sum.elim L (fun _ => k) b)) =
      Matrix.fromBlocks M (Matrix.of fun a (_ : Fin 1) => β (S a) k)
        (Matrix.of fun (_ : Fin 1) b => β i (L b)) (Matrix.of fun _ _ => β i k) := by
    ext (a | a) (b | b) <;> rfl
  have : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr w557112)
  rw [w465220, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hz
  have h2 := (mul_eq_zero.mp hz).resolve_left w557112
  rw [Matrix.det_unique, Matrix.sub_apply, sub_eq_zero] at h2
  simpa only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul] using h2

private theorem w147048 {n r : ℕ} (S : Fin n → Fin r) (h : Fin n → Fin r → ℂ) :
    ∑ i, ∑ a ∈ Finset.univ.filter (fun a => S a = i), h a i = ∑ a, h a (S a) := by
  rw [← Finset.sum_fiberwise Finset.univ S (fun a => h a (S a))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

theorem w304266 {ι : Type} {r : ℕ} (β : Fin r → ℕ → w012249 p)
    (C : ι → ℕ → ℕ → w012249 p)
    (w908846 : ∀ x k, (fun l => (C x k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)))
    (hcol : ∀ x l, (fun k => (C x k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ))) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ι → Fin r → Fin r → w012249 p, ∀ x k l,
      ∑ i, ∑ i', m x i i' * β i k * β i' l = n * C x k l := by
  classical
  obtain ⟨d, S, L, w557112, hA1⟩ := w552734 fun i k => (β i k : ℂ)
  set M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b => (β (S a) (L b) : ℂ) with hM
  have w888057 : ∀ i k, (β i k : ℂ) = ∑ a, ∑ b, (β i (L b) : ℂ) * M⁻¹ b a * β (S a) k := hA1
  have hA2 : ∀ w : ℕ → ℂ, w ∈ Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) →
      ∀ k, w k = ∑ a, ∑ b, w (L b) * M⁻¹ b a * β (S a) k := by
    intro w hw k
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, c i * (β i k : ℂ)
        = ∑ i, c i * ∑ a, ∑ b, (β i (L b) : ℂ) * M⁻¹ b a * β (S a) k :=
          Finset.sum_congr rfl fun i _ => by rw [← w888057]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have hC : ∀ x k l, (C x k l : ℂ) = ∑ a, ∑ b, ∑ a', ∑ b',
      (C x (L b') (L b) : ℂ) * M⁻¹ b' a' * M⁻¹ b a * β (S a') k * β (S a) l := by
    intro x k l
    have h1 : (C x k l : ℂ) = ∑ a, ∑ b, (C x k (L b) : ℂ) * M⁻¹ b a * β (S a) l :=
      hA2 _ (w908846 x k) l
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h2 : (C x k (L b) : ℂ) =
        ∑ a', ∑ b', (C x (L b') (L b) : ℂ) * M⁻¹ b' a' * β (S a') k :=
      hA2 _ (hcol x (L b)) k
    rw [h2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b' _ => by ring
  set δ : w012249 p := (Matrix.of fun a b => β (S a) (L b)).det with hδ
  set A : Matrix (Fin d) (Fin d) (w012249 p) :=
    (Matrix.of fun a b => β (S a) (L b)).adjugate with hA
  have w852606 : (δ : ℂ) = M.det := RingHom.map_det (w012249 p).subtype _
  have hAC : ∀ b a, (A b a : ℂ) = M.adjugate b a := fun b a =>
    congrFun (congrFun (RingHom.map_adjugate (w012249 p).subtype
      (Matrix.of fun a b => β (S a) (L b))) b) a
  have hinv : ∀ b a, M⁻¹ b a = (M.det)⁻¹ * M.adjugate b a := fun b a => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hδ2 : ((δ ^ 2 : w012249 p) : ℂ) ≠ 0 := by
    push_cast
    rw [w852606]
    exact pow_ne_zero 2 w557112
  obtain ⟨w, hw, N, hN, w226332⟩ := w402585 (δ ^ 2).2 hδ2
  refine ⟨N, hN, fun x i i' => ⟨w, hw⟩ *
    ∑ a ∈ Finset.univ.filter (fun a => S a = i'), ∑ a' ∈ Finset.univ.filter (fun a => S a = i),
      ∑ b, ∑ b', C x (L b') (L b) * A b' a' * A b a, fun x k l => ?_⟩
  apply Subtype.ext
  push_cast
  have hL : ∑ i, ∑ i', w * (∑ a ∈ Finset.univ.filter (fun a => S a = i'),
      ∑ a' ∈ Finset.univ.filter (fun a => S a = i),
        ∑ b, ∑ b', (C x (L b') (L b) : ℂ) * A b' a' * A b a) * β i k * β i' l =
      ∑ a, ∑ a', ∑ b, ∑ b', w * ((C x (L b') (L b) : ℂ) * A b' a' * A b a) *
        β (S a') k * β (S a) l := by
    calc _ = ∑ i, ∑ i', ∑ a ∈ Finset.univ.filter (fun a => S a = i'),
          ∑ a' ∈ Finset.univ.filter (fun a => S a = i), ∑ b, ∑ b',
            w * ((C x (L b') (L b) : ℂ) * A b' a' * A b a) * β i k * β i' l := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, ∑ a, ∑ a' ∈ Finset.univ.filter (fun a => S a = i), ∑ b, ∑ b',
            w * ((C x (L b') (L b) : ℂ) * A b' a' * A b a) * β i k * β (S a) l :=
          Finset.sum_congr rfl fun i _ => w147048 S (fun a i' => ∑ a' ∈ Finset.univ.filter
            (fun a => S a = i), ∑ b, ∑ b',
              w * ((C x (L b') (L b) : ℂ) * A b' a' * A b a) * β i k * β i' l)
      _ = ∑ a, ∑ i, ∑ a' ∈ Finset.univ.filter (fun a => S a = i), ∑ b, ∑ b',
            w * ((C x (L b') (L b) : ℂ) * A b' a' * A b a) * β i k * β (S a) l :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => w147048 S (fun a' i => ∑ b, ∑ b',
            w * ((C x (L b') (L b) : ℂ) * A b' a' * A b a) * β i k * β (S a) l)
  rw [hL, hC x k l, ← w226332]
  push_cast
  rw [w852606, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [hinv, hinv, hAC, hAC]
  field_simp

end w387988
