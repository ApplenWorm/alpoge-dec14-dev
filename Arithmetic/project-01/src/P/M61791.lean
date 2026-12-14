import P.M45289
import P.M19154
set_option autoImplicit false

noncomputable section
namespace w675311.C.v511044
open MvPolynomial Set Matrix w341306 w675311.E
variable {k L σ τ : Type} [Field k] [Field L] [Algebra k L]

theorem w387345 {d : ℕ} {F : MvPolynomial σ k} (h : F.IsHomogeneous d) (c : L) (x : σ → L) : aeval (fun i => x i * c) F = aeval x F * c ^ d := by
  rw [F.as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α m => ?_
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support m, mul_assoc]
theorem v509008 {d : ℕ} {F : MvPolynomial σ k} (h : F.IsHomogeneous d) {x : σ → L} {c : L} {O : ValuationSubring L} (o : Over k O) (m : ∀ j, x j / c ∈ O) : aeval x F / c ^ d ∈ O := by
  rw [div_eq_mul_inv, ← inv_pow, ← w387345 h]
  exact eval₂_mem (fun _ _ => o _) fun j => div_eq_mul_inv (x j) c ▸ m j
theorem w453116 [CharZero k] {z : τ → L} (d : ∀ P : MvPolynomial τ k, aeval z P = 0 → ∀ j, aeval z (pderiv j P) = 0) : AlgebraicIndependent k z := by
  classical
  have s : ∀ n (P : MvPolynomial τ k), aeval z P = 0 → (∀ m ∈ P.support, m.degree < n) → P = 0 := fun n => by
    induction n with
    | zero => exact fun P _ h => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m q => (h m q).not_ge (Nat.zero_le _))
    | succ n ih =>
      intro P p h
      have e : ∀ j m, m ∈ (pderiv j P).support ↔ m + Finsupp.single j 1 ∈ P.support := fun j m => by simp [coeff_pderiv, Nat.cast_add_one_ne_zero]
      have c : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ P).2 fun m q j => by_contra fun s => by
        have := ih _ (d P p j) fun m' q' => by simpa using h _ ((e j m').1 q')
        simpa [this] using (e j (m - Finsupp.single j 1)).2 (by rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero s))]))
      rw [c, aeval_C, map_eq_zero] at p
      rw [c, p, map_zero]
  exact algebraicIndependent_iff.2 fun P p => s _ P p fun m q => Nat.lt_succ_of_le (le_totalDegree q)
theorem w382262 {I : Type} {x : σ → L} {M ρ : I → L} {H : σ × I → L} {E m : ℕ} (r : ∀ a b, ρ a * M b = ρ b * M a) (w575353 : ∃ a, ρ a ≠ 0) {u : σ × I} (x0 : x u.1 ≠ 0) (m0 : M u.2 ≠ 0)
    (h : ∀ v, x u.1 ^ E * H v * M u.2 ^ m - x v.1 ^ E * H u * M v.2 ^ m = 0) : ∃ g, ∀ v, H v = g * (x v.1 ^ E * ρ v.2 ^ m) := by
  obtain ⟨a, n⟩ := w575353
  refine ⟨H u / (x u.1 ^ E * ρ u.2 ^ m), fun v => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ x0) (pow_ne_zero _ (left_ne_zero_of_mul ((r a u.2).symm.trans_ne (mul_ne_zero n m0)))))]
  have := congrArg (· ^ m) (r v.2 u.2)
  simp only [mul_pow] at this
  exact mul_right_cancel₀ (pow_ne_zero m m0) (by linear_combination ρ u.2 ^ m * h v - H u * x v.1 ^ E * this)
theorem v924429 [CharZero k] (w641148 : w803620.w710439) {n m : ℕ} {y : Fin n → L} {D : Fin n → Derivation k L L} (f : w803620.w387038 y D) (m0 : 0 < m) {g : Fin (n + 1) → L} (r : ∀ i, w803620.w161820 D m (fun _ => 1) (g i))
    (w586492 : g 0 ≠ 0) (a : AlgebraicIndependent k fun i : Fin n => g i.succ / g 0) : GT.w909576 k L := by
  refine (w641148 k L f.fg _ y D f _ _).2 (a.isTranscendenceBasis_of_trdeg_le_of_finite f.tb.cardinalMk_eq_trdeg.ge).isAlgebraic_field m m0 _ w586492 fun O o => ?_
  obtain ⟨β, b, w277002, e⟩ := w803620.w549013 (fun i : Fin n => g i.succ / g 0) O
  obtain ⟨i, rfl⟩ : ∃ i, β = g i / g 0 := b.elim (fun q => ⟨0, q.trans (div_self w586492).symm⟩) fun ⟨i, q⟩ => ⟨_, q.symm⟩
  have := (r i O o).smul (g' := (g i / g 0)⁻¹) (γ' := (O.valuation (g i / g 0))⁻¹) (by rw [mul_one, map_inv₀])
  rwa [e, inv_div, div_mul_cancel₀ _ (div_ne_zero_iff.1 w277002).1] at this
variable [Fintype σ]
theorem v113546 (D : Derivation k L L) (x : σ → L) (f : MvPolynomial σ k) : D (aeval x f) = ∑ i, aeval x (pderiv i f) * D (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X f j a => simp [a, add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite]
theorem v833398 {ξ w : σ → L} {F : τ → MvPolynomial σ k} (h : ∀ a, aeval ξ (F a) = 0 ∧ ∑ i, aeval ξ (pderiv i (F a)) * w i = 0) {u f : MvPolynomial σ k} (m : u * f ∈ Ideal.span (range F))
    (n : aeval ξ u ≠ 0) (z : aeval ξ f = 0) : ∑ i, aeval ξ (pderiv i f) * w i = 0 := by
  have l : ∀ a b : MvPolynomial σ k, aeval ξ b = 0 → ∑ i, aeval ξ (pderiv i (a * b)) * w i = aeval ξ a * ∑ i, aeval ξ (pderiv i b) * w i := fun a b q => by
    simp [q, Finset.mul_sum, mul_assoc]
  have s : ∀ g ∈ Ideal.span (range F), aeval ξ g = 0 ∧ ∑ i, aeval ξ (pderiv i g) * w i = 0 := fun g q => by
    induction q using Submodule.span_induction with
    | mem g q => exact q.elim fun a e => e ▸ h a
    | zero => simp
    | add a b _ _ p q => simp [p, q, add_mul, Finset.sum_add_distrib]
    | smul a b _ p => rw [smul_eq_mul, l a b p.1, map_mul, p.1, p.2, mul_zero, and_self]
  exact (mul_eq_zero.1 ((l u f z).symm.trans (s _ m).2)).resolve_left n
theorem w393737 {c : ℕ} (F : Fin c → MvPolynomial σ k) (κ : Fin c → σ) {x w : σ → k} (h : ∀ a, ∑ i, eval x (pderiv i (F a)) * w i = 0) : ∃ V : σ → MvPolynomial σ k,
    (∀ a, ∑ i, pderiv i (F a) * V i = 0) ∧ ∀ i, eval x (V i) = eval x (Matrix.of fun a b => pderiv (κ b) (F a)).det * w i := by
  classical
  obtain ⟨Q, e⟩ : ∃ Q, Q = Matrix.of fun a b => pderiv (κ b) (F a) := ⟨_, rfl⟩
  rw [← e]
  refine ⟨fun i => Q.det * C (w i) - ∑ b, if κ b = i then (Q.adjugate *ᵥ fun a => ∑ j, pderiv j (F a) * C (w j)) b else 0, fun a => ?_, fun i => ?_⟩
  · have := congrFun (mulVec_mulVec (fun a => ∑ j, pderiv j (F a) * C (w j)) Q Q.adjugate) a
    rw [mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at this
    generalize (Q.adjugate *ᵥ fun a => ∑ j, pderiv j (F a) * C (w j)) = v at this ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero, mul_left_comm _ Q.det]
    rw [Finset.sum_comm, ← this, e]
    simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, apply_ite (eval x), h]
theorem v777704 [CharZero k] {n : ℕ} {ξ : σ → L} {x : σ → k} (sp : ∀ f, aeval ξ f = 0 → eval x f = 0) {V : Fin n → σ → MvPolynomial σ k} {δ : Fin n → Derivation k L L}
    (d : ∀ a j, δ a (ξ j) = aeval ξ (V a j)) {h : Fin (n + 1) → MvPolynomial σ k} (r : ∀ c : Fin (n + 1) → k, ∑ i, c i * eval x (h i) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i)) * eval x (V a j) = 0) → c = 0) : aeval ξ (h 0) ≠ 0 ∧ AlgebraicIndependent k fun i : Fin n => aeval ξ (h i.succ) / aeval ξ (h 0) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial σ k) := Matrix.of fun i => Fin.cons (h i) fun a => ∑ j, pderiv j (h i) * V a j
  have r' : ∀ c : Fin (n + 1) → L, ∑ i, c i * aeval ξ (h i) = 0 → (∀ a, ∑ i, c i * δ a (aeval ξ (h i)) = 0) → c = 0 := fun c p q =>
    eq_zero_of_vecMul_eq_zero (M := (aeval ξ : _ →ₐ[k] L).mapMatrix A) (fun z => by
      obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (((eval x).map_det A).symm.trans (sp _ ((AlgHom.map_det _ A).trans z)))
      exact c0 (r c (congrFun e 0) fun a => by simpa [A, vecMul, dotProduct] using congrFun e a.succ))
      (funext (Fin.cases p fun a => by simpa [A, vecMul, dotProduct, v113546, d] using q a))
  obtain ⟨H, e⟩ : ∃ H : Fin (n + 1) → L, ∀ i, aeval ξ (h i) = H i := ⟨_, fun _ => rfl⟩
  simp only [e] at r' ⊢
  have n0 : H 0 ≠ 0 := fun z => one_ne_zero (congrFun (r' (Fin.cons 1 0) (by simp [Fin.sum_univ_succ, z]) fun a => by simp [Fin.sum_univ_succ, z]) 0)
  obtain ⟨z, e'⟩ : ∃ z : Fin n → L, ∀ i, H i.succ = H 0 * z i := ⟨_, fun i => (mul_div_cancel₀ _ n0).symm⟩
  simp only [e', mul_div_cancel_left₀ _ n0]
  refine ⟨n0, w453116 fun P p j => congrFun (r' (Fin.cons (-∑ i, aeval z (pderiv i P) * z i) fun i => aeval z (pderiv i P)) ?_ fun a => ?_) j.succ⟩
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e', neg_mul, Finset.sum_mul, mul_assoc, mul_comm (H 0), neg_add_cancel]
  · have := congrArg (H 0 * ·) (v113546 (δ a) z P)
    simp only [p, map_zero, mul_zero, Finset.mul_sum] at this
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e', Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ (H 0), ← this, neg_mul, Finset.sum_mul,
      mul_assoc, zero_add, neg_add_cancel]
theorem v537254 (o : v119115) [CharZero k] {N n c : ℕ} {J : Type} [Fintype J] {G : J → v288669 N k} (s : w802996 c G) {ξ : Fin N → L} (top : IntermediateField.adjoin k (range ξ) = ⊤)
    (z : ∀ f, aeval ξ f = 0 ↔ f ∈ v609327 (gen G)) {x : Fin N → k} (p : w300491 G x) {w : Fin n → Fin N → k} (t : ∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) {h : Fin (n + 1) → v288669 N k}
    (r : ∀ c : Fin (n + 1) → k, ∑ i, c i * eval x (h i) = 0 → (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i)) * w a j = 0) → c = 0) :
    aeval ξ (h 0) ≠ 0 ∧ AlgebraicIndependent k fun i : Fin n => aeval ξ (h i.succ) / aeval ξ (h 0) := by
  have on := ((o.gen N k J G).1 k (RingHom.id k) x).1.2 p
  have sp : ∀ f, aeval ξ f = 0 → eval x f = 0 := fun f q => (((o.sat N k _).2.2.2.1 k _ x).1.2 on).2 f ((z f).1 q)
  obtain ⟨ι, κ, u, m, n0⟩ := s k _ x on
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n0
  obtain ⟨l, x0⟩ := Function.ne_iff.1 p.1
  choose V v₁ v₂ using fun a => w393737 (fun b => G (ι b)) κ fun b => t a (ι b)
  have m' : ∀ g ∈ gen G, u * g ∈ gen (G ∘ ι) := fun g q => (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft (v288669 N k) u) (gen (G ∘ ι)))).2 (range_subset_iff.2 m) q
  have tg : ∀ a (f : v288669 N k), aeval ξ f = 0 → ∑ i, aeval ξ (pderiv i f) * aeval ξ (V a i) = 0 := fun a f q => by
    obtain ⟨e, b⟩ : ∃ e : ℕ, X l ^ e * f ∈ gen G := (z f).1 q l
    refine v833398 (F := G ∘ ι) (u := u * X l ^ e) (fun b => ⟨(z _).2 ((o.sat N k _).1 (Ideal.subset_span ⟨ι b, rfl⟩)), ?_⟩) (by rw [mul_assoc]; exact m' _ b) (fun y => ?_) q
    · have := congrArg (aeval ξ) (v₁ a b)
      simp only [map_sum, map_mul, map_zero] at this
      exact this
    · have := sp _ y
      rw [map_mul, map_pow, eval_X] at this
      exact mul_ne_zero n0.1 (pow_ne_zero e x0) this
  choose δ d using fun a => o.derive N k L ξ (fun j => aeval ξ (V a j)) top (tg a)
  refine v777704 sp d fun c a b => r c a fun i => ?_
  have := b i
  obtain ⟨Δ, e, n1⟩ : ∃ Δ, (∀ a j, eval x (V a j) = Δ * w a j) ∧ Δ ≠ 0 := ⟨_, v₂, n0.2⟩
  simp only [e, mul_left_comm _ Δ, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left n1
omit [Fintype σ] in
theorem v343061 {R : Type} [Field R] [Algebra k R] [Algebra R L] [IsScalarTower k R L] {n s : ℕ} {x : σ → R} {T : L} {h : Fin (n + 1) → MvPolynomial σ k} (hh : ∀ i, (h i).IsHomogeneous s)
    {g : Fin (n + 1) → R} {c : R} (e : ∀ i, aeval x (h i) = g i * c) (a : aeval (fun i => algebraMap R L (x i) * T) (h 0) ≠ 0 ∧ AlgebraicIndependent k fun i : Fin n =>
      aeval (fun i => algebraMap R L (x i) * T) (h i.succ) / aeval (fun i => algebraMap R L (x i) * T) (h 0)) : g 0 ≠ 0 ∧ AlgebraicIndependent k fun i : Fin n => g i.succ / g 0 := by
  have q : ∀ i, aeval (fun i => algebraMap R L (x i) * T) (h i) = algebraMap R L (g i) * (algebraMap R L c * T ^ s) := fun i => by
    rw [w387345 (hh i), ← mul_assoc, ← map_mul, ← e, ← aeval_algebraMap_apply]
    rfl
  simp only [q] at a
  simp only [mul_div_mul_right _ _ (right_ne_zero_of_mul a.1), ← map_div₀] at a
  exact ⟨(map_ne_zero _).1 (left_ne_zero_of_mul a.1), .of_comp (IsScalarTower.toAlgHom k R L) a.2⟩
theorem v294300 {g r x : L} (n : x ≠ 0) (e m a b : ℕ) : g * (r * x ^ a / x ^ b) ^ m = g * (x ^ (e + m * a) * r ^ m) / x ^ (e + m * b) := by
  rw [div_pow]
  field_simp
  ring
end w675311.C.v511044
