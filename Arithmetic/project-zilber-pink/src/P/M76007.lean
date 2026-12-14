module

public import P.M88242

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem w221234 {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def w084632 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem w382906 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : w084632 K w 0 β = 0 := by
  simp only [w084632, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem w618407 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (w084632 K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [w084632, hx, dite_true]
  rw [mul_comm]
  rfl

private def w280240 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (w084632 K w (P.coeff m) β : ℂ)

private theorem w982212 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (w280240 K w P β).coeff m = w084632 K w (P.coeff m) β := by
  classical
  rw [w280240, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, w382906]; rfl

private theorem w655183 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • w280240 K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, w982212]
  exact w618407 K w (hP m)

private theorem w494703 {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (w605702 : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (w280240 K w A β, w280240 K w B β) := by
    intro f
    have hA := w655183 K w (hW A (Or.inl rfl))
    have hB := w655183 K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (w280240 K w A β, w280240 K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have w226699 : ∀ (P : MvPolynomial σ ℂ) β m, (w280240 K w P β).coeff m ∈ K := by
    intro P β m
    rw [w982212]
    exact (w084632 K w (P.coeff m) β).2
  have w107972 : ∀ i β, ℓ i (w280240 K w A β, w280240 K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (w280240 K w A β, w280240 K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (w280240 K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (w280240 K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (w221234 K (fun m => (hℓ i m).1) (w226699 A β))
      (w221234 K (fun m => (hℓ i m).2) (w226699 B β))
  have w050337 : ∀ i β, ℓ i (w280240 K w A β, w280240 K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (w280240 K w A β, w280240 K w B β), w107972 i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ w605702)
  refine ⟨w280240 K w A β, w280240 K w B β, w226699 A β, w226699 B β, ?_, ?_,
    fun i => w050337 i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [w982212, h, w382906] at hm
    exact hm rfl
  · intro m hm h
    rw [w982212, h, w382906] at hm
    exact hm rfl

end Descent

theorem w750567 (h : w926974 g M) :
    w257018 g M := by
  intro hM τ _ I b A B d e hA hB w759487 z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ ×
      MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (w200916 M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have w605702 : ∀ P Q, lam (P, Q) = eval (w200916 M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', w882300, w553085, w802501, w344089, w050337, w713276⟩ :=
    w494703 (w101956 M) ℓ hℓ lam ((hiff A B).mp w759487)
      (by rw [w605702]; exact hz)
  refine ⟨A', B', w882300, w553085, ⟨fun m hm => hA.1 (w802501 m hm), fun m hm => hA.2 (w802501 m hm)⟩,
    ⟨fun m hm => hB.1 (w344089 m hm), fun m hm => hB.2 (w344089 m hm)⟩, (hiff A' B').mpr w050337, ?_⟩
  rwa [w605702] at w713276


section Linear

variable {σ : Type}

private theorem w119233 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def w654144 (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [w119233 f (P + Q) (support_add (p := P) (q := Q)),
      w119233 f P Finset.subset_union_left, w119233 f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [w119233 f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem w466785 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    w654144 f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem w902111 (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    w654144 f (monomial m 1) = f m := by
  classical
  rw [w466785, w119233 f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem w994773 {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : w654144 f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem w051657 (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section w090445

private def w276756 {R : Type} [CommRing R] (I : Option (Fin g) → w935068 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (w043739 g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def w738681 {R : Type} [CommRing R] (I : Option (Fin g) → w935068 g M)
    (b : w935068 g M) : MvPolynomial (w043739 g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem w647866 {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem w485797 (K : Subfield ℂ) (I : Option (Fin g) → w935068 g M) :
    MvPolynomial.map K.subtype (w276756 (R := K) I).det = (w276756 (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [w276756]

private theorem w126354 (K : Subfield ℂ) (I : Option (Fin g) → w935068 g M)
    (b : w935068 g M) :
    MvPolynomial.map K.subtype (w738681 (R := K) I b) = w738681 (R := ℂ) I b := by
  simp [w738681]

private theorem w646758 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → w935068 g M) :
    eval (w170417 M τ z) (w276756 (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      w938599 M τ z I := by
  have w409795 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have w573381 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← w573381, mul_comm, ← Matrix.det_mul_row]
  unfold w938599
  congr 1
  ext s t
  cases t with
  | none => simp [v, w276756, w170417, w200916]
  | some j =>
    simp only [v, w276756, w170417, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, w645936]
    rw [mul_div_cancel₀ _ w409795]

end w090445

theorem w819950 : w228532 := by
  intro g M w354342 w119982 huniq hM I b
  let K := w101956 M
  let D : MvPolynomial (w043739 g M) ℂ := (w276756 (R := ℂ) I).det
  let Y : MvPolynomial (w043739 g M) ℂ := w738681 (R := ℂ) I b
  let w876644 : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ →ₗ[ℂ]
      MvPolynomial (w043739 g M) ℂ := (rename Sum.inl).toLinearMap
  let w810839 : (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ ×
      MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) →ₗ[ℂ]
        MvPolynomial (w043739 g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ w876644 ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ w876644 ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, w810839 (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ ×
        MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) →ₗ[ℂ] ℂ := fun w294945 =>
    w654144 (fun m => w724644 m w294945.1 w294945.2) ∘ₗ w810839
  have hℓ : ∀ w294945 A B, ℓ w294945 (A, B) = w800728 (w810839 (A, B)) w294945.1 w294945.2 := fun _ _ _ => rfl
  have w295639 : ∀ (w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, w654144 (fun m => w724644 m w294945.1 w294945.2)
      (monomial m 1) ∈ K := fun w294945 m => by
    rw [w902111]; exact (w119982 hM m w294945.1 w294945.2).1
  refine ⟨_, ℓ, fun w294945 m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show w654144 _ (w810839 (monomial m 1, 0)) ∈ K
    have : w810839 (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * w738681 (R := K) I b)) := by
      simp [hQ, Y, map_rename, w126354]
    rw [this]
    exact w221234 K (w295639 w294945) (w647866 K _)
  · show w654144 _ (w810839 (0, monomial m 1)) ∈ K
    have : w810839 (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (w276756 (R := K) I).det) := by
      simp [hQ, D, map_rename, w485797]
    rw [this]
    exact w221234 K (w295639 w294945) (w647866 K _)
  have w409795 : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (w170417 M τ z) (w810839 (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (w200916 M τ z) B * w938599 M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (w200916 M τ z) A * w667951 M τ b ^ 2 *
          w304546 M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← w646758 τ z I, hQ]
    have w994600 : ∀ P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ,
        eval (w170417 M τ z) (rename Sum.inl P) = eval (w200916 M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, w994600, w994600]
    simp only [D, Y, w738681, map_mul, map_pow, eval_X, w170417, Sum.elim_inl, w200916,
      Sum.elim_inr]
    ring
  have w232022 : w169616 M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ z : Fin g → ℂ, eval (w170417 M τ z) (w810839 (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right w409795
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [w232022]
  constructor
  · intro w759487
    have h0 := huniq (M ^ 2) (fun w294945 => ℓ w294945 (A, B)) (pow_pos hM 2) (fun w294945 hAv => ?_)
      (fun τ z hτ => by
        have := w354342 hM (w810839 (A, B)) τ z hτ
        rw [w759487 τ hτ z] at this
        exact this)
    · exact fun w294945 => congrFun h0 w294945
    · obtain ⟨m, hm⟩ := w994773 hAv
      exact (w119982 hM m w294945.1 w294945.2).2 hm
  · intro h0 τ hτ z
    have h := (w354342 hM (w810839 (A, B)) τ z hτ).2
    have hz : ∀ w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        w800728 (w810839 (A, B)) w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z = 0 := by
      intro w294945
      rw [← hℓ, h0 w294945, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem w522163 (w354342 : w302764 g M)
    (w119982 : w807343 g M) (huniq : w574196 g) :
    w257018 g M :=
  w750567 (w819950 g M w354342 w119982 huniq)

end w439130.w611278
