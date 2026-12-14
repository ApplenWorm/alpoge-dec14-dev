import Mathlib
set_option autoImplicit false

namespace w858682.w105255
open MvPolynomial Finset NumberField Matrix
noncomputable section
variable {σ κ Λ R Ω E : Type} [CommRing R] [Field Ω] [Field E] {d : ℕ}
theorem w191094 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval x p) = aeval (fun i => φ (x i)) p :=
  (map_aeval x φ p).trans (eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl)
theorem w266514 (φ : E →+* Ω) (x : κ → E) (y : Λ → E) (p : MvPolynomial (κ ⊕ Λ) ℤ) :
    φ (aeval (Sum.elim x y) p) = aeval (Sum.elim (φ ∘ x) (φ ∘ y)) p :=
  (w191094 φ _ p).trans (congrArg (aeval · p) (_root_.funext fun i => by cases i <;> rfl))
theorem w595307 {κ' Λ' : Type} (x : κ → Ω) (y : Λ → Ω) (f : κ' → κ) (g : Λ' → Λ) (p : MvPolynomial (κ' ⊕ Λ') ℤ) :
    aeval (Sum.elim x y) (rename (Sum.map f g) p) = aeval (Sum.elim (x ∘ f) (y ∘ g)) p := by
  rw [aeval_rename, Sum.elim_comp_map]
theorem v343061 [CharZero Ω] (w : κ → Ω) (lam : Λ → ℚ) (P : MvPolynomial (κ ⊕ Λ) ℤ) : ∃ Q : MvPolynomial κ ℚ,
    Q.totalDegree ≤ P.totalDegree ∧ aeval w Q = aeval (Sum.elim w fun l => (lam l : Ω)) P := by
  refine ⟨aeval (Sum.elim X fun l => C (lam l)) P, ?_, (w191094 (aeval w : MvPolynomial κ ℚ →ₐ[ℚ] Ω).toRingHom _ P).trans
    (congrArg (aeval · P) (_root_.funext fun i => by cases i <;> simp))⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m h => (totalDegree_mul _ _).trans (le_trans ?_ (le_totalDegree h))
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (mul_le_of_le_one_right' (by cases i <;> simp)))
def ev (x : κ → Ω) (mu : Λ → Ω) : MvPolynomial (κ ⊕ Λ) ℤ →+* Ω := (aeval (Sum.elim x mu)).toRingHom
theorem w362701 (x : κ → Ω) (mu : Λ → Ω) (P) : aeval (Sum.elim x mu) P = ev x mu P := rfl
theorem w684456 (x : κ → Ω) (mu : Λ → Ω) (i) : ev x mu (X (.inl i)) = x i := aeval_X _ _
theorem w660582 (x : κ → Ω) (mu : Λ → Ω) (i) : ev x mu (X (.inr i)) = mu i := aeval_X _ _
theorem w395293 (x : κ → Ω) (mu : Λ → Ω) (P) : ev x mu (rename Sum.inl P) = aeval x P := aeval_rename _ _ _
theorem w269440 (a s q b p : Ω) : a * s * q / (b * p) = a / b * s / (p / q) := by
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
theorem toq [CharZero Ω] {z : σ → Ω} {H : MvPolynomial σ ℤ} (a : H ≠ 0) (b : H.totalDegree ≤ d) (c : aeval z H = 0) :
    ∃ P : MvPolynomial σ ℚ, P ≠ 0 ∧ P.totalDegree ≤ d ∧ aeval z P = 0 := ⟨MvPolynomial.map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _
  (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 a, (sup_mono (support_map_subset _ H)).trans b,
    (aeval_map_algebraMap ℚ z H).trans c⟩
theorem v957874 [CharZero Ω] (w : κ → Ω) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : n.totalDegree ≤ d) (b : m.totalDegree ≤ d)
    (z : ev w (fun l => (lam l : Ω)) m ≠ 0) : ∃ P : Polynomial (MvPolynomial κ ℚ), P.natDegree ≤ 1 ∧ (∀ i, (P.coeff i).totalDegree ≤ d) ∧
      P.map (aeval w).toRingHom ≠ 0 ∧ P.eval₂ (aeval w).toRingHom (ev w (fun l => (lam l : Ω)) n / ev w (fun l => (lam l : Ω)) m) = 0 := by
  obtain ⟨N, n1, w570428⟩ := v343061 w lam n
  obtain ⟨M, m1, w066881⟩ := v343061 w lam m
  rw [w362701] at w570428 w066881
  generalize ev w (fun l => (lam l : Ω)) = φ at *
  replace n1 := n1.trans a
  replace m1 := m1.trans b
  change (aeval w).toRingHom _ = _ at w570428 w066881
  generalize (aeval w : MvPolynomial κ ℚ →ₐ[ℚ] Ω).toRingHom = ψ at *
  refine ⟨Polynomial.C M * Polynomial.X + Polynomial.C (-N), Polynomial.natDegree_linear_le, fun i => ?_, fun e => z ?_, ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    exact (totalDegree_add _ _).trans (max_le (by split_ifs <;> simp [m1]) (by split_ifs <;> simp [n1]))
  · have := Polynomial.ext_iff.1 e 1
    rwa [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ, add_zero, ite_eq_left rfl,
      w066881, Polynomial.coeff_zero] at this
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, map_neg, w066881, w570428,
    mul_div_cancel₀ _ z, add_neg_cancel]
theorem w107538 [CharZero Ω] [DecidableEq κ] (D : Derivation ℚ Ω Ω) {y : κ → Ω} {a : κ} (h : ∀ b, D (y b) = if a = b then 1 else 0)
    (lam : Λ → ℚ) (P : MvPolynomial (κ ⊕ Λ) ℤ) : D (aeval (Sum.elim y fun l => (lam l : Ω)) P) =
      aeval (Sum.elim y fun l => (lam l : Ω)) (pderiv (.inl a) P) := by
  classical
  have z : ∀ q : ℚ, D q = 0 := D.map_algebraMap
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => cases i <;> simp [u, h, z, Pi.single_apply, eq_comm, apply_ite]
variable [Fintype σ] [DecidableEq σ]
theorem w743612 (φ : R →+* Ω) (A : σ → σ → R) (v : σ → R) : (of fun a i => φ (A a i) / φ (v i)).det = φ (of A).det / φ (∏ i, v i) := by
  simp only [div_eq_inv_mul, map_prod, ← prod_inv_distrib]
  rw [φ.map_det]
  exact det_mul_row _ _
def w648733 (c : (σ → Fin (d + 1)) → R) (z : σ → R) : R := ∑ μ, c μ * ∏ l, z l ^ (μ l : ℕ)
theorem w646945 (φ : R →+* Ω) (c : (σ → Fin (d + 1)) → R) (z : σ → R) : φ (w648733 c z) = w648733 (fun μ => φ (c μ)) fun l => φ (z l) := by
  simp [w648733]
theorem w673033 [CharZero Ω] {P : MvPolynomial σ ℚ} (h : P.totalDegree ≤ d) (z : σ → Ω) :
    ∃ c : (σ → Fin (d + 1)) → ℚ, w648733 (fun μ => (c μ : Ω)) z = aeval z P := by
  obtain ⟨e, he⟩ : ∃ e : (σ → Fin (d + 1)) → σ →₀ ℕ, ∀ k s, k s = e k s := ⟨fun k => Finsupp.equivFunOnFinite.symm fun s => k s,
    fun _ _ => rfl⟩
  refine ⟨fun μ => P.coeff (e μ), ?_⟩
  simp only [w648733, he, aeval_def, eval₂_eq']
  exact ((sum_subset (s₂ := univ.image e) (f := fun m => algebraMap ℚ Ω (P.coeff m) * ∏ i, z i ^ m i) (fun m c => mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le ((monomial_le_degreeOf s c).trans
    ((degreeOf_le_totalDegree _ _).trans h))⟩, mem_univ _, Finsupp.ext fun _ => (he _ _).symm⟩) fun m _ c => by
      rw [notMem_support_iff.1 c, map_zero, zero_mul]).trans (sum_image fun k _ l _ c => _root_.funext fun s =>
        Fin.ext (by rw [he, c, he]))).symm
def w130284 (o : σ) (c : (σ → Fin (d + 1)) → R) (n m : σ → R) : R :=
  n o * ∑ μ, c μ * ∏ l, n l ^ (μ l : ℕ) * m l ^ (d - μ l) - m o * ∏ l, m l ^ d
theorem w482321 (φ : R →+* Ω) {o : σ} {c : (σ → Fin (d + 1)) → R} {n m : σ → R} (h : ∀ l, φ (m l) ≠ 0) :
    φ (w130284 o c n m) = 0 ↔ φ (n o) / φ (m o) * w648733 (fun μ => φ (c μ)) (fun l => φ (n l) / φ (m l)) = 1 := by
  have e : ∀ (μ : σ → Fin (d + 1)) l, φ (n l) ^ (μ l : ℕ) * φ (m l) ^ (d - μ l) = (φ (n l) / φ (m l)) ^ (μ l : ℕ) * φ (m l) ^ d :=
    fun μ l => by rw [div_pow, pow_sub₀ _ (h l) (μ l).is_le]; ring
  simp only [w130284, map_sub, map_mul, map_sum, map_prod, map_pow, e]
  simp only [prod_mul_distrib, ← mul_assoc, ← sum_mul]
  rw [← sub_mul, mul_eq_zero_iff_right (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (h l)), sub_eq_zero, div_mul_eq_mul_div,
    div_eq_one_iff_eq (h o), w648733]
variable [NumberField E] {c : (σ → Fin (d + 1)) → E} {z : σ → E} {a : E} {N : ℕ}
def w878349 (p : FinitePlace E) : ValuationSubring E where
  carrier := {x | p x ≤ 1}
  mul_mem' {a b} h k := (map_mul p a b).trans_le ((mul_le_of_le_one_left (apply_nonneg p b) h).trans k)
  one_mem' := (map_one p).le
  add_mem' h k := (p.add_le _ _).trans (max_le h k)
  zero_mem' := (map_zero p).trans_le zero_le_one
  neg_mem' {a} h := (p.1.map_neg a).trans_le h
  mem_or_inv_mem' a := (le_total (p a) 1).imp_right fun h => (map_inv₀ p a).trans_le (inv_le_one_of_one_le₀ h)
theorem w950578 (p : FinitePlace E) (h : ∀ μ, IsIntegral ℤ (N * c μ)) (k : ∀ l, p (z l) ≤ 1) (e : a * w648733 c z = 1) (M : ℕ) :
    p (M * N : ℕ) ≤ p a := by
  have : (N * w648733 c z : E) ∈ w878349 p := by
    simp only [w648733, mul_sum, ← mul_assoc]
    exact sum_mem fun μ _ => mul_mem (((IsIntegrallyClosed.isIntegral_iff (R := w878349 p)).1 (h μ).tower_top).elim fun y e => e ▸ y.2)
      (prod_mem fun l _ => pow_mem (k l) _)
  rw [show ((M * N : ℕ) : E) = a * (M * (N * w648733 c z)) by push_cast; linear_combination -M * N * e, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (mul_mem (natCast_mem (w878349 p) M) this)
omit [NumberField E] in
theorem v418865 (p : InfinitePlace E) (h : ∀ μ, p (c μ) ≤ N) (k : ∀ l, p (z l) ≤ 1) (e : a * w648733 c z = 1) {M : ℕ}
    (m : (d + 1) ^ Fintype.card σ ≤ M) : 1 ≤ (M * N : ℕ) * p a := by
  rw [← map_one p, ← e, map_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (((p.1.sum_le _ _).trans (sum_le_card_nsmul _ _ (N : ℝ) fun μ _ => ?_)).trans ?_) (apply_nonneg _ _)
  · rw [map_mul, map_prod]
    exact (mul_le_of_le_one_right (apply_nonneg _ _) (prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun l _ =>
      (map_pow _ _ _).trans_le (pow_le_one₀ (apply_nonneg _ _) (k l)))).trans (h μ)
  rw [nsmul_eq_mul, ← Nat.cast_mul]
  exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (by simpa using m))
omit [DecidableEq σ] in
theorem v574921 [Nonempty σ] (p : FinitePlace E) {s : σ → ℚ} {ξ : ℚ} {e : ℕ} {O : ValuationSubring ℚ}
    (o : ∀ x, x ∈ O ↔ p x ≤ 1) (h : (univ.sup fun k => O.valuation (s k)) = O.valuation ξ ^ e) : ⨆ k, p (s k) = p ξ ^ e := by
  have l : ∀ a b, O.valuation a ≤ O.valuation b → p a ≤ p b := fun a b h => by
    obtain ⟨t, rfl⟩ := (O.valuation_le_iff a b).1 h
    rw [Rat.cast_mul, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) ((o _).1 t.2)
  rw [← map_pow] at h
  rw [← map_pow, ← Rat.cast_pow]
  obtain ⟨k, -, m⟩ := exists_mem_eq_sup univ univ_nonempty fun k => O.valuation (s k)
  exact (ciSup_le fun j => l _ _ (h ▸ le_sup (f := fun k => O.valuation (s k)) (mem_univ j))).antisymm
    ((l _ _ (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s k)) k))
omit [NumberField E] in
theorem w972899 {F : Type} [FunLike F E ℝ] [MonoidWithZeroHomClass F E ℝ] (p : F) {γ j s : E} {e : ℕ} (h : γ ≠ 0) :
    p (j ^ e * s / γ ^ e) * p γ ^ e = p j ^ e * p s := by
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero e h), map_mul, map_pow]
variable {B : Type} {j : B → E} {s : κ → E} {e : ℕ} {β : B} {k : κ} (h : a ≠ 0)
include h
omit [NumberField E] in
theorem w301616 (p : InfinitePlace E) (n : 0 < N) (t : (∀ β k, p (j β ^ e * s k / a ^ e) ≤ 1) → 1 ≤ N * p (j β ^ e * s k / a ^ e)) :
    ∃ β k, p a ^ e ≤ N * (p (j β) ^ e * p (s k)) := by
  obtain ⟨β, k, u⟩ : ∃ β k, 1 ≤ N * p (j β ^ e * s k / a ^ e) := by_contra fun z => z ⟨_, _, t fun β k => not_lt.1 fun u =>
    z ⟨β, k, one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 n) u.le⟩⟩
  exact ⟨β, k, by rw [← w972899 p h, ← mul_assoc]; exact le_mul_of_one_le_left (by positivity) u⟩
theorem w440264 (p : FinitePlace E) {v : B → Λ → E} (t : (∀ β k, p (j β ^ e * s k / a ^ e) ≤ 1) → p N ≤ p (j β ^ e * s k / a ^ e) ∧
    ∀ l, (p (v β l) ≤ 1 → p N ≤ p (v β l)) ∧ (p (v β l)⁻¹ ≤ 1 → p N ≤ p (v β l)⁻¹)) : ∃ β k, p N * p a ^ e ≤ p (j β) ^ e * p (s k) ∧
      (p N = 1 → (∀ l, p (v β l) = 1) ∨ p a ^ e < p (j β) ^ e * p (s k)) := by
  have z := pow_pos (FinitePlace.pos_iff (w := p).2 h) e
  simp only [← w972899 p h]
  by_cases u : ∀ β k, p (j β ^ e * s k / a ^ e) ≤ 1
  · refine ⟨β, k, mul_le_mul_of_nonneg_right (t u).1 z.le, fun n => .inl fun l => ?_⟩
    have := (t u).2 l
    rw [n, map_inv₀] at this
    exact (le_total _ 1).elim (fun c => c.antisymm (this.1 c)) fun c =>
      ((one_le_inv₀ (one_pos.trans_le c)).1 (this.2 (inv_le_one_of_one_le₀ c))).antisymm c
  push Not at u
  obtain ⟨β, k, u⟩ := u
  exact ⟨β, k, mul_le_mul_of_nonneg_right (le_trans (natCast_mem (w878349 p) N) u.le) z.le, fun _ => .inr (lt_mul_of_one_lt_left z u)⟩

end
end w858682.w105255
