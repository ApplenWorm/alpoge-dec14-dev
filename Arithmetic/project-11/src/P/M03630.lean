import P.M05258

section

noncomputable section
namespace w403962.w820376.w552837
open Polynomial

namespace w005691

theorem w477551 {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (v622635 t).Monic ∧ (v622635 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [v622635, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem w393583 {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (v622635 t).map f = v622635 (fun l => f (t l)) := by
  simp [v622635, Polynomial.map_sum]

theorem w005212 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    (hd : Module.finrank ℚ F = d) : v622635 (w759676.w913974 d x₀) = (Algebra.lmul ℚ F
        x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul ℚ F x₀)
  have hn : (Algebra.lmul ℚ F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [v622635, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul ℚ F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem w380901 {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem w853765 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem w271719 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (w853765 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← w380901 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one, Matrix.charpoly_diagonal]

theorem w092993 {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem w289253 {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem w226777 {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, w289253, w289253, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def w888535 (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem w013100 {L : Type} [CommRing L] (f : PowerSeries L) :
    w888535 L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl

theorem w115333 {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
      (TrivSqZeroExt.inlHom L L))).snd = (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem w013166 {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end w005691

open w005691 in
theorem w533763 : w005691 := by
  intro w962639 w027095 F L _ _ _ _ _ d x₀ σ u γ hd w636541
  classical
  set t := w759676.w913974 d x₀ with ht
  set U : ℚ[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := v622635 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) with hG
  have w977443 : (v622635 t).map (algebraMap ℚ L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, w005212 x₀ hd, w271719 σ x₀ hd]
  have hsym : ∀ s ∈ v446644 d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom
    have hmem : s ∈ w488361 (φ ∘ γ) := List.mem_append_left _ hs
    rw [w962639.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have w029106 : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap ℚ L).injective
      simpa [φ] using h0
    rw [w636541.2 f hf w029106, map_zero]
  obtain ⟨a, w292498, -, w789555⟩ := w027095 L d G (w477551 _).1 (w477551 _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) w292498
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ L) (γ l)) =
        algebraMap ℚ L (t l) :=
      fun l => by rw [← (w636541.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
    rw [hG, w393583] at h
    simp only [h1] at h
    rw [← w977443, w393583, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← w092993, hconst, w092993]
  obtain ⟨e, he⟩ := w226777 _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [w292498]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((v622635 t).map (algebraMap ℚ F)) with hm
  have w874352 : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← w092993, ← w977443, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [w874352]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [w292498, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [w789555 j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const,
      w289253 (fun j => PowerSeries.coeff 0 (a j)) y, hroots, ← w874352]
  have w432456 : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have w736210 : G ≠ 0 := (w477551 _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff w736210).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have w713276 : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left w713276
  have w309902 : G.map (w888535 L) =
      ((v622635 t).map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, w888535 L (PowerSeries.map (algebraMap ℚ L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap ℚ L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap ℚ L (u l)) :=
      fun l => by rw [w013100, PowerSeries.coeff_map, PowerSeries.coeff_map, (w636541.1 l).1,
                    (w636541.1 l).2,
        w013166]
    rw [hG, w393583, w393583, w393583, hU]
    simp only [h1, v622635, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
      map_C, C_add, C_mul, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (w888535 L z).snd) w432456
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, w309902, w013100, he i, map_add, ← smul_eq_C_mul,
    map_smul, smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
    hasseDeriv_map (TrivSqZeroExt.inlHom L L), w115333, hasseDeriv_map, hasseDeriv_map,
    derivative_map, eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : ℚ[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (v622635 t).map (algebraMap ℚ F) ≠ 0 := ((w477551 t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (v622635 t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((v622635 t).map (algebraMap ℚ F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (v622635 t).map (algebraMap ℚ F))
        (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (v622635 t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo

end w403962.w820376.w552837
