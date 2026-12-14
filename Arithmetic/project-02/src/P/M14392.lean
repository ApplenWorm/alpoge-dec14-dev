import P.M82044

noncomputable section

namespace w439130.w893729.v240138

open Module w285463 IsLocalRing MvPolynomial Matrix

theorem w820618 {A B Q M σ ι : Type} [CommRing A] [CommRing B] [CommRing Q] [Algebra A B] [AddCommGroup M] [Module Q M]
    [Fintype σ] (T : Algebra.Presentation A B σ ι) (P : B →+* Q) (e : σ → M)
    (h : ∀ j, ∑ l, P (aeval T.val (pderiv l (T.relation j))) • e l = 0) : ∃ D : B →+ M,
      (∀ p : MvPolynomial σ A, D (aeval T.val p) = ∑ l, P (aeval T.val (pderiv l p)) • e l) ∧
      (∀ a b, D (a * b) = P a • D b + P b • D a) ∧ ∀ a ∈ Set.range (algebraMap A B), D a = 0 := by
  let G : MvPolynomial σ A →+ M := .mk' (fun p => ∑ l, P (aeval T.val (pderiv l p)) • e l) fun p q => by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  have mul (p q) : G (p * q) = P (aeval T.val p) • G q + P (aeval T.val q) • G p := by
    simp only [G, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  have ker (p) (hp : aeval T.val p = 0) : G p = 0 := by
    rw [← RingHom.mem_ker, ← T.ker_eq_ker_aeval_val, ← T.span_range_relation_eq_ker] at hp
    induction hp using Submodule.span_induction with
    | mem _ hp => obtain ⟨j, rfl⟩ := hp; exact h j
    | zero => exact map_zero G
    | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
    | smul a p hp b =>
      rw [Ideal.submodule_span_eq, T.span_range_relation_eq_ker, T.ker_eq_ker_aeval_val, RingHom.mem_ker] at hp
      rw [smul_eq_mul, mul, b, hp, map_zero, smul_zero, zero_smul, add_zero]
  have eq (p b) (hp : aeval T.val p = b) : G (T.σ b) = G p := by
    rw [← sub_eq_zero, ← map_sub]
    exact ker _ (by rw [map_sub, T.aeval_val_σ, hp, sub_self])
  refine ⟨.mk' (fun b => G (T.σ b)) fun a b => ?_, fun p => eq p _ rfl, fun a b => ?_, ?_⟩
  · rw [← map_add]
    exact eq _ _ (by simp only [map_add, T.aeval_val_σ])
  · refine (eq (T.σ a * T.σ b) _ (by simp only [map_mul, T.aeval_val_σ])).trans ?_
    rw [mul, T.aeval_val_σ, T.aeval_val_σ]
    rfl
  · rintro _ ⟨a, rfl⟩
    exact (eq (C a) _ (aeval_C _ _)).trans (by simp [G])

def w581994 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (T : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (p : MvPolynomial (Fin (n + 1)) A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  .of fun i j => aeval T.val (pderiv j (Fin.cons (α := fun _ => _) p T.relation i))

theorem w529761 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] {n : ℕ} {δ : Derivation A B B}
    (T : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (hδ : ∀ p, δ (aeval T.val p) = (w581994 T p).det) (hN : w300133 δ)
    (P : B →+* k) (h0 : ∀ b, P (δ b) = 0)
    (h : ∀ p l i, (((w581994 T p).map P).updateRow i (Pi.single l 1)).det = 0) : False := by
  obtain ⟨u, u0, hu⟩ := exists_mulVec_eq_zero_iff.2 (det_eq_zero_of_row_eq_zero (A := (w581994 T 0).map P) 0 fun j => by
    simp [w581994])
  obtain ⟨D, e1, e2, w694113⟩ := w820618 T P u fun j => congrFun hu j.succ
  let _ : Algebra B k := P.toAlgebra
  let _ : Algebra A k := (P.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B k := .of_algebraMap_eq' rfl
  let d : Derivation A B k := .mk' ⟨D, fun a b => by
    change D (a • b) = P (algebraMap A B a) * D b
    rw [Algebra.smul_def, e2, w694113 _ ⟨a, rfl⟩, smul_zero, add_zero, smul_eq_mul]⟩ e2
  refine u0 (funext fun l => ?_)
  have h1 : D (aeval T.val (X (R := A) l)) = 0 := w836126 δ hN d h0 (fun b => by
    rw [← T.aeval_val_σ b, hδ, w592257]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← cramer_transpose_apply, pi_eq_sum_univ' fun j => d (w581994 T _ i j), map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, Pi.smul_apply, cramer_transpose_apply]
    exact smul_eq_zero_of_right _ (h _ l i)) _
  rw [e1, Finset.sum_eq_single l (fun j _ hj => by simp [hj.symm]) (by simp)] at h1
  simpa using h1

theorem v711957 : w507421 := by
  rintro A B E _ _ _ _ δ Q ⟨n, T, hδ⟩ hN P R ρ ⟨b₀, h0⟩ hρ H
  by_contra hR
  have w669257 : R ≠ 0 := fun h => hR (h ▸ zero_mem Q)
  obtain ⟨π, hq⟩ : ∃ π : Q, (π : E) = R⁻¹ := ⟨⟨R⁻¹, (Q.mem_or_inv_mem R).resolve_left hR⟩, rfl⟩
  have w837908 : IsLocalRing.residue Q π = 0 := (residue_eq_zero_iff _).2 fun h => by
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have : R⁻¹ * u = 1 := hq ▸ congrArg Subtype.val hu
    exact hR ((inv_mul_eq_one₀ w669257).1 this ▸ u.2)
  have hπ (b) : P (δ b) = π * ρ b := Subtype.ext (by
    change _ = (π : E) * (ρ b : E)
    rw [hq, hρ, inv_mul_cancel_left₀ w669257])
  have hd (p) : δ (aeval T.val p) = (w581994 T p).det := (hδ p).trans (AlgHom.map_det _ _)
  obtain ⟨N, hN'⟩ : ∃ N : _ → Matrix _ _ Q, ∀ p, N p = (w581994 T p).map P := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (Fin (n + 1)) A → Fin (n + 1) → Q, ∀ p,
    r p = fun l => P (aeval T.val (pderiv l p)) := ⟨fun p l => P (aeval T.val (pderiv l p)), fun _ => rfl⟩
  have n0 (p) : N p 0 = r p := by rw [hN', hr]; exact funext fun l => by simp [w581994]
  have n1 (p j) : N p (Fin.succ j) = r (T.relation j) := by rw [hN', hr]; exact funext fun l => by simp [w581994]
  have w570428 (p) : (N p).det = π * ρ (aeval T.val p) := by rw [← hπ, hN', hd, RingHom.map_det, RingHom.mapMatrix_apply]
  have hX (l) : r (X l) = Pi.single l 1 := by
    rw [hr]
    exact funext fun j => by by_cases h : j = l <;> simp [h, Ne.symm]
  have up (p q) : (N p).updateRow 0 (r q) = N q := by
    funext i
    cases i using Fin.cases
    · rw [updateRow_self, n0]
    · rw [updateRow_ne (Fin.succ_ne_zero _), n1, n1]
  let W := Submodule.span Q (.range fun j => r (T.relation j))
  have row (p) : ∑ l, P (aeval T.val (pderiv l p)) • W.mkQ (Pi.single l 1) = W.mkQ (r p) := by
    simp only [← map_smul, ← map_sum, hr p]
    exact congrArg _ (pi_eq_sum_univ' _).symm
  obtain ⟨D, d1, d2, d3⟩ := w820618 T P (fun l => W.mkQ (Pi.single l 1)) fun j =>
    (row _).trans ((Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨j, rfl⟩))
  have adj (p l i) : IsLocalRing.residue Q (cramer (N p)ᵀ (Pi.single l 1) i) = 0 := by
    have e0 : cramer (N p)ᵀ (Pi.single l 1) 0 = π * ρ (aeval T.val (X (R := A) l)) := by
      rw [cramer_transpose_apply, ← hX, up, w570428]
    cases i using Fin.cases with
    | zero => rw [e0, map_mul, w837908, zero_mul]
    | succ i =>
    have h1 := H _ D d2 d3 (aeval T.val p) (aeval T.val (X (R := A) l))
    rw [d1, d1, row, row, ← map_smul, ← map_smul, hX] at h1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 ((Submodule.Quotient.eq W).1 h1)
    have h2 := mulVec_cramer (N p)ᵀ (Pi.single l 1)
    rw [mulVec_transpose, vecMul_eq_sum, Fin.sum_univ_succ, det_transpose, e0, w570428, n0] at h2
    simp only [n1] at h2
    have h3 := eq_zero_of_vecMul_eq_zero (M := N (T.σ b₀)) (by rwa [w570428, ← hπ, T.aeval_val_σ])
      (v := Fin.cons 0 fun j => cramer (N p)ᵀ (Pi.single l 1) j.succ - π * c j) (by
        rw [vecMul_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
        simp only [Fin.cons_succ, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, n1]
        rw [eq_sub_of_add_eq' h2, hc, smul_sub, mul_smul, mul_smul, sub_self])
    have h4 := congrFun h3 i.succ
    rw [Fin.cons_succ, Pi.zero_apply, sub_eq_zero] at h4
    rw [h4, map_mul, w837908, zero_mul]
  refine w529761 T hd hN ((IsLocalRing.residue Q).comp P) (fun b => by
    rw [RingHom.comp_apply, hπ, map_mul, w837908, zero_mul]) fun p l i => ?_
  have h := adj p l i
  rw [cramer_transpose_apply, RingHom.map_det, hN'] at h
  refine (congrArg det (Matrix.ext fun a j => ?_)).trans h
  by_cases h1 : a = i <;> by_cases h2 : j = l <;> simp [updateRow_apply, h1, h2]

end w439130.w893729.v240138
