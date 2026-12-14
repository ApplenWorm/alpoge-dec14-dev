import P.M48035
import P.M31692

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w934757
open MvPolynomial Set Function Matrix
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k K F M S A κ ι τ : Type} [Field k] [Field K] [Field F] [Field M] [CommRing S] [CommRing A] {j : ℕ}

theorem w086941 [Finite κ] {P : MvPolynomial κ A} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → A)
    (a : ι → Fin j → κ), P = ∑ i, C (c i) * ∏ l, X (a i l) := by
  have := Fintype.ofFinite κ
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, P.as_sum.trans ?_⟩
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => monomial_eq.trans (congrArg _ (((e d).symm.prod_comp fun p => X p.1).trans ?_).symm)
  simp [Fintype.prod_sigma, Finsupp.prod_fintype]
theorem w176056 [Finite κ] [Algebra A S] {P : MvPolynomial κ A} (h : P.IsHomogeneous j) (s : S) (x : κ → S) :
    aeval (fun i => x i * s) P = aeval x P * s ^ j := by
  obtain ⟨ι, _, c, a, rfl⟩ := w086941 h
  simp [Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]
theorem w644741 [Finite κ] {e : ℕ} {P : MvPolynomial κ A} (h : P.IsHomogeneous (j * e)) : ∃ Q : MvPolynomial (Fin e → κ) A,
    Q.IsHomogeneous j ∧ ∀ (S : Type) [CommRing S] [Algebra A S] (x : κ → S), aeval (fun I => ∏ l, x (I l)) Q = aeval x P := by
  obtain ⟨ι, _, c, a, rfl⟩ := w086941 h
  refine ⟨∑ i, C (c i) * ∏ b : Fin j, X fun l => a i (finProdFinEquiv (b, l)), IsHomogeneous.sum _ _ _ fun i _ =>
    IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun b : Fin j => X fun l => a i (finProdFinEquiv (b, l)))
        (fun _ => 1) fun l _ => isHomogeneous_X A _) _, fun S _ _ x => ?_⟩
  simp only [map_sum, map_mul, map_prod, aeval_X, aeval_C, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
theorem w308761 [Finite τ] [CharZero k] {P : MvPolynomial (Option τ) k} (h : P.IsHomogeneous j) (n : P ≠ 0) :
    aeval (fun o : Option τ => o.elim (1 : MvPolynomial τ k) X) P ≠ 0 := fun z => by
  obtain ⟨c, hc⟩ := w128737 (mul_ne_zero (X_ne_zero none) n)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hc
  have := w176056 h (c none : k) fun o => aeval (fun i => (c (some i) / c none : k)) (o.elim (1 : MvPolynomial τ k) X)
  rw [← comp_aeval_apply, z, map_zero, zero_mul] at this
  refine hc.2 (Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this)
  rintro (_ | i) <;> simp [hc.1]

section
variable [Algebra k K]
theorem w264436 {V : Type} [AddCommGroup V] [Module K V] (s : Finset ι) (c : ι → K) (m : ι → V) : ∑ i ∈ s, c i • m i ∈
    Submodule.span K (range fun Λ : K →ₗ[k] k => ∑ i ∈ s, algebraMap k K (Λ (c i)) • m i) := by
  classical
  let b := Module.Basis.ofVectorSpace k K
  rw [Finset.sum_congr rfl fun i u => show c i • m i = ∑ l ∈ s.biUnion fun i => (b.repr (c i)).support,
    b l • algebraMap k K (b.coord l (c i)) • m i by
      conv_lhs => rw [← b.linearCombination_repr (c i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (c i)).support) u) (fun i a => a • b i) fun _ _ => zero_smul _ _,
        Finset.sum_smul]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, Algebra.smul_def, mul_comm]; rfl, Finset.sum_comm]
  exact sum_mem fun l _ => by
    rw [← Finset.smul_sum]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.coord l, rfl⟩)
theorem w901390 {V : Type} [AddCommGroup V] [Module K V] {s : Finset ι} {c : ι → K} {m : ι → V} (h : ∑ i ∈ s, c i • m i ≠ 0) :
    ∃ Λ : K →ₗ[k] k, ∑ i ∈ s, algebraMap k K (Λ (c i)) • m i ≠ 0 := by_contra fun n => h ((Submodule.span_le (p := ⊥)).2
  (range_subset_iff.2 fun Λ => by_contra fun z => n ⟨Λ, z⟩) (w264436 (k := k) s c m))
def v325187 (Λ : K →ₗ[k] k) (P : MvPolynomial κ K) : MvPolynomial κ k := ∑ d ∈ P.support, monomial d (Λ (P.coeff d))
theorem w440622 (Λ : K →ₗ[k] k) {P : MvPolynomial κ K} (h : P.IsHomogeneous j) : (v325187 Λ P).IsHomogeneous j :=
  .sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun z => (mem_support_iff.1 a) (h.coeff_eq_zero z))
theorem w500416 [Algebra K S] [Algebra k S] [IsScalarTower k K S] {v : κ → S} {P : MvPolynomial κ K} (h : aeval v P ≠ 0) :
    ∃ Λ : K →ₗ[k] k, aeval v (v325187 Λ P) ≠ 0 := by
  rw [aeval_def, eval₂_eq] at h
  simp only [← Algebra.smul_def] at h
  refine (w901390 h).imp fun Λ u => ?_
  simpa only [v325187, map_sum, aeval_monomial, ← Algebra.smul_def, algebraMap_smul, Finsupp.prod] using u
variable [Algebra K M] [Algebra F M] [Algebra k F]
def w071842 (Λ : K →ₗ[k] k) (L : M →ₗ[F] F) : Prop := ∀ c x, L (algebraMap K M c * algebraMap F M x) = Λ c • x
theorem w071842.v751435 {Λ : K →ₗ[k] k} {L : M →ₗ[F] F} (h : w071842 Λ L) (u : κ → F) (P : MvPolynomial κ K) :
    L (aeval (fun i => algebraMap F M (u i)) P) = aeval u (v325187 Λ P) := by
  rw [aeval_def, eval₂_eq, v325187, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [h, aeval_monomial, Algebra.smul_def]
  rfl
variable [Algebra k M] [IsScalarTower k K M] [IsScalarTower k F M]
theorem proj (ld : ∀ (ι : Type) (s : Finset ι) (c : ι → K) (x : ι → F), ∑ i ∈ s, algebraMap K M (c i) * algebraMap F M (x i) = 0 →
    ∀ Λ : K →ₗ[k] k, ∑ i ∈ s, Λ (c i) • x i = 0) (Λ : K →ₗ[k] k) : ∃ L : M →ₗ[F] F, w071842 Λ L := by
  classical
  let b := Module.Basis.ofVectorSpace k K
  have li : LinearIndependent F fun i => algebraMap K M (b i) := linearIndependent_iff'.2 fun s x e i u => by
    simpa [Finsupp.single_apply, u] using ld _ s b x (by simpa only [Algebra.smul_def, mul_comm] using e) (b.coord i)
  obtain ⟨L, h⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr F fun i => algebraMap k F (Λ (b i)))
  have e : L.restrictScalars k ∘ₗ (IsScalarTower.toAlgHom k K M).toLinearMap = Algebra.linearMap k F ∘ₗ Λ := b.ext fun i =>
    (congrArg L (Module.Basis.coe_span_apply li i).symm).trans ((LinearMap.congr_fun h _).trans (Module.Basis.constr_basis ..))
  exact ⟨L, fun c x => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, Algebra.smul_def (Λ c), mul_comm]
    exact congrArg _ (LinearMap.congr_fun e c)⟩
theorem w566004 [IsAlgClosed k] (pj : ∀ Λ : K →ₗ[k] k, ∃ L : M →ₗ[F] F, w071842 Λ L) {G : Set F} {m : M} {N : ℕ}
    (h : m ∈ Submodule.span K (range (algebraMap F M))) (g : ∀ (Λ : K →ₗ[k] k) L, w071842 Λ L → ∀ x, x ^ N = L (m ^ N) → x ∈ G) :
    m ∈ Submodule.span K (algebraMap F M '' G) := by_contra fun n => by
  obtain ⟨l, c, y, rfl⟩ := Submodule.mem_span_set'.1 h
  choose x hx using fun i => (y i).2
  obtain ⟨φ, f1, f2⟩ := Submodule.exists_le_ker_of_notMem n
  obtain ⟨Λ', u⟩ := w901390 (k := k) (s := Finset.univ) (c := fun i => φ (y i)) (m := c) (by simpa [mul_comm] using f1)
  obtain ⟨w, w247127, w187560⟩ := v749107 c (P := ∑ i, C (Λ' (φ (y i))) * X i) (by simpa using u)
  obtain ⟨Λ, e⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (aeval (R := k) c).toLinearMap).ge
    ((Submodule.mem_dualAnnihilator (aeval (R := k) w).toLinearMap).2 w187560)
  obtain ⟨L, p⟩ := pj Λ
  have q : ∀ Q : MvPolynomial (Fin l) F, L (aeval (fun i => algebraMap K M (c i)) Q) = aeval (fun i => algebraMap k F (w i)) Q :=
    fun Q => by
      induction Q using MvPolynomial.induction_on' with
      | add _ _ a b => simp only [map_add, a, b]
      | monomial d a =>
        have := LinearMap.congr_fun e (monomial d 1)
        simp only [LinearMap.dualMap_apply, AlgHom.toLinearMap_apply, aeval_monomial, map_one, one_mul, Finsupp.prod] at this
        simp only [aeval_monomial, Finsupp.prod, ← map_pow, ← map_prod]
        rw [mul_comm, p, this, Algebra.smul_def, mul_comm]
        rfl
  have := congrArg Λ' (f2 (Submodule.subset_span ⟨_, g Λ L p (∑ i, w i • x i) (by
    have := (q ((∑ i, x i • X i) ^ N)).symm
    simp only [map_pow, map_sum, map_smul, aeval_X] at this
    simpa only [Algebra.smul_def, hx, mul_comm, Algebra.algebraMap_self, RingHom.id_apply] using this), rfl⟩))
  simp only [map_sum, show ∀ (c : k) x, algebraMap F M (c • x) = c • algebraMap F M x from map_smul
    (IsScalarTower.toAlgHom k F M), hx, LinearMap.map_smul_of_tower, map_smul, map_zero] at this
  exact w247127 (by simpa [mul_comm] using this)
end

theorem w141689 {R Ω O : Type} [CommRing R] [CommRing Ω] [CommRing O] {i : R →+* Ω} (n : Injective i) (φ : O →+* Ω) (t : R →+* S)
    (h : ∀ a, ∃ f g, IsUnit (t g) ∧ φ a * i g = i f) : ∃ ψ : O →+* S, ∀ a f g, φ a * i g = i f → ψ a * t g = t f := by
  choose f g u e using h
  choose ψ p using fun a => (u a).dvd (a := t (f a))
  have q : ∀ a f' g', φ a * i g' = i f' → ψ a * t g' = t f' := fun a f' g' w => (u a).mul_left_cancel (by
    rw [← mul_assoc, ← p, ← map_mul, ← map_mul]
    exact congrArg t (n (by rw [map_mul, map_mul, ← e, ← w]; ring)))
  exact ⟨⟨⟨⟨ψ, by simpa using q 1 1 1 (by simp)⟩, fun a b => ((u a).mul (u b)).mul_right_cancel (by
    rw [← map_mul, q _ (f a * f b) _ (by simp only [map_mul, ← e]; ring)]
    simp only [map_mul, p]; ring)⟩, by simpa using q 0 0 1 (by simp), fun a b => ((u a).mul (u b)).mul_right_cancel (by
    rw [← map_mul, q _ (f a * g b + f b * g a) _ (by simp only [map_mul, map_add, ← e]; ring)]
    simp only [map_mul, map_add, p]; ring)⟩, q⟩
theorem w164810 {P : (τ →₀ ℕ) → Prop} (z : P 0) (s : ∀ d b, P d → P (d + Finsupp.single b 1)) (d : τ →₀ ℕ) : P d := by
  induction d using Finsupp.induction with
  | zero => exact z
  | single_add a n f u v ih =>
    clear u v
    induction n with
    | zero => simpa using ih
    | succ n h => rw [Finsupp.single_add, add_right_comm]; exact s _ _ h
theorem w276288 {n : ℕ} (D : Fin n → S → S) (h : ∀ p, w132905 (RingHom.id S) (D p)) (u : Fin (n + 1) → S) (u0 : u 0 = 1) (g : S) :
    (of fun i => Fin.cons (u i * g) fun p => D p (u i * g) : Matrix (Fin (n + 1)) (Fin (n + 1)) S).det =
      g ^ (n + 1) * (of fun p b : Fin n => D p (u b.succ)).det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons g fun p => D p g) fun b => Fin.cons 0
    fun p => g * D p (u b.succ))) (Fin.cons 0 fun b => u b.succ) 0 rfl (fun i l => by
      cases i using Fin.cases <;> cases l using Fin.cases <;> simp [u0, (h _).2, (h _).v122109, add_comm, mul_comm]),
    det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by simp, ← det_transpose (of fun p b => D p _),
    pow_succ', mul_assoc g]
  have := det_smul (of fun p b : Fin n => D p (u b.succ))ᵀ g
  rw [Fintype.card_fin] at this
  exact (add_zero _).trans (congrArg₂ (· * ·) (by simp) ((congrArg det (Matrix.ext fun _ _ => by simp)).trans this))

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra k A] [IsDomain A]
theorem w609898 [IsDomain S] {i : A →+* S} {δ : A → S} (h : w132905 i δ) (n : Injective i) {t : τ → A} (z : ∀ b, δ (t b) = 0) {y : A}
    (a : IsAlgebraic (adjoin k (range t)) y) : δ y = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap k A).injective
  refine h.v784864 n (fun ⟨b, u⟩ => show δ b = 0 from ?_) a
  induction u using Algebra.adjoin_induction with
  | mem _ u => exact u.elim fun b e => e ▸ z b
  | algebraMap c =>
    refine h.v784864 (A := ℤ) n (fun a => ?_) (((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (Algebra.IsAlgebraic.isAlgebraic c)).algHom
      (algebraMap k A).toIntAlgHom)
    obtain ⟨ψ, e⟩ := h.hom
    rw [← (e _).2]
    simp
  | add _ _ _ _ u v => rw [h.1, u, v, add_zero]
  | mul _ _ _ _ u v => rw [h.2, u, v]; simp
variable [DecidableEq τ] [Fintype τ]
variable (k) in
structure v405338 (t : τ → A) (D : τ → A → A) : Prop where
  al : ∀ y : A, IsAlgebraic (adjoin k (range t)) y
  w107538 : ∀ b, w132905 (RingHom.id A) (D b)
  dt : ∀ a b, D a (t b) = if b = a then 1 else 0
variable {t : τ → A} {D : τ → A → A}
theorem v405338.v113546 (c : v405338 k t D) [IsDomain S] {i : A →+* S} {δ : A → S} (h : w132905 i δ) (n : Injective i) (y : A) :
    δ y = ∑ b, δ (t b) * i (D b y) :=
  sub_eq_zero.1 (w609898 (i := i) (δ := fun y => δ y - ∑ b, δ (t b) * i (D b y)) ⟨fun _ _ => by
    simp only [h.1, (c.w107538 _).1, map_add, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
    simp only [h.2, (c.w107538 _).2, map_add, map_mul, RingHom.id_apply, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul,
      Finset.mul_sum, Finset.sum_mul, mul_left_comm (δ _), mul_assoc]
    ring⟩ n (fun b => by simp [c.dt, apply_ite i]) (c.al y))
theorem v405338.det (c : v405338 k t D) [IsDomain S] {i : A →+* S} {δ : τ → A → S} (h : ∀ p, w132905 i (δ p)) (n : Injective i) (y : τ → A) :
    (of fun p b => δ p (y b)).det = (of fun p b => δ p (t b)).det * i (of fun p b => D p (y b)).det := by
  rw [RingHom.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => c.v113546 (h p) n _)
omit [IsDomain A] [Fintype τ] [Algebra.IsAlgebraic ℚ k] in
theorem w524362 [Nontrivial A] (h : ∀ b, w132905 (RingHom.id A) (D b)) (c : ∀ b a, D b (algebraMap k A a) = 0)
    (dt : ∀ a b, D a (t b) = if b = a then 1 else 0) : AlgebraicIndependent k t :=
  w495463 D (fun b => (h b).v665726) fun b => (h b).v481252 (c b) _ fun j => (dt b j).trans (by
    simp only [pderiv_X, Pi.single_apply]
    split_ifs <;> simp)
variable [Algebra k K]
theorem v405338.v233583 (c : v405338 k t D) (θ : A →ₐ[k] MvPowerSeries τ K) {e : τ → K} {s : K} (s0 : s ≠ 0)
    (h : ∀ b, θ (t b) = .C (e b) + .C s * .X b) (d : τ →₀ ℕ) (b : τ) (y : A) :
    MvPowerSeries.coeff (d + .single b 1) (θ y) = s * MvPowerSeries.coeff d (θ (D b y)) / (d b + 1) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := NoZeroDivisors.to_isDomain (MvPowerSeries τ K)
  have p : ∀ a b, MvPowerSeries.pderiv (R := K) a (θ (t b)) = if b = a then .C s else 0 := fun a b => by
    simp [h, MvPowerSeries.pderiv_X, Pi.single_apply]
  have i := w524362 (k := k) (t := fun b => θ (t b)) (D := fun a f => .C s⁻¹ * MvPowerSeries.pderiv (R := K) a f)
    (fun _ => ⟨fun _ _ => by simp [mul_add], fun _ _ => by simp; ring⟩)
    (fun _ _ => by simp [MvPowerSeries.algebraMap_apply]) fun a b => by simp [p, ← map_mul, s0]
  have n : Injective θ := (injective_iff_map_eq_zero _).2 fun y u => by_contra fun z => Ideal.comap_ne_bot_of_algebraic_mem
    (I := RingHom.ker θ) z u (c.al y) (eq_bot_iff.2 fun a v => (w471619.1 a.2).elim fun P w => Subtype.ext (by
      rw [← w, algebraicIndependent_iff.1 i P ((comp_aeval_apply t θ P).symm.trans ((congrArg θ w).trans v)), map_zero]; rfl))
  rw [eq_div_iff (Nat.cast_add_one_ne_zero _), ← MvPowerSeries.coeff_pderiv, c.v113546 (i := θ.toRingHom)
    (δ := fun y => MvPowerSeries.pderiv (R := K) b (θ y)) ⟨by simp, by simp [mul_comm]⟩ n y]
  simp [p]
theorem v405338.v777704 (c : v405338 k t D) : AlgebraicIndependent k t := w524362 c.w107538 (fun b a => w609898 (k := k) (t := Empty.elim) (c.w107538 b)
  injective_id nofun (isAlgebraic_algebraMap (algebraMap k (adjoin k _) a))) c.dt
variable [Algebra k F] {t : τ → F} {D : τ → F → F}
theorem v405338.v121055 (c : v405338 k t D) (O : Subalgebra k F) (h1 : ∀ b, t b ∈ O) (h2 : ∀ b, ∀ y ∈ O, D b y ∈ O) :
    v405338 k (fun b => (⟨_, h1 b⟩ : O)) fun b y => ⟨_, h2 b y.1 y.2⟩ := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have i : AlgebraicIndependent k fun b => (⟨_, h1 b⟩ : O) := .of_comp O.val c.v777704
  refine ⟨fun y => w320139 O.val.toRingHom Subtype.val_injective i fun δ d z => w609898 (t := t) d injective_id z (c.al y.1),
    fun b => ⟨fun x y => Subtype.ext ((c.w107538 b).1 x.1 y.1), fun x y => Subtype.ext ((c.w107538 b).2 x.1 y.1)⟩, fun a b =>
      Subtype.ext ((c.dt a b).trans ?_)⟩
  split_ifs <;> simp
theorem v405338.w317477 (c : v405338 k t D) : ∃ Θ : F →ₐ[k] MvPowerSeries τ F, (∀ y, MvPowerSeries.constantCoeff (Θ y) = y) ∧
    ∀ b, Θ (t b) = .C (t b) + .C 1 * .X b := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial τ k) F := (faithfulSMul_iff_algebraMap_injective _ _).2 c.v777704
  have := w536464 (MvPolynomial τ k) F
  obtain ⟨Θ, g1, g2⟩ := w581521.v974137.T.w026323 (eval₂Hom (MvPowerSeries.C.comp C) fun b : τ => .C (X b : MvPolynomial τ k) + .X b)
    (fun a => by
      induction a using MvPolynomial.induction_on with
      | C a => simp
      | add _ _ u v => rw [map_add, map_add, u, v]
      | mul_X _ _ u => rw [map_mul, map_mul, u]; simp) F
  exact ⟨⟨Θ, fun a => by simpa [RingHom.algebraMap_toAlgebra, MvPowerSeries.algebraMap_apply] using RingHom.congr_fun g1 (C a)⟩,
    g2, fun b => by simpa [RingHom.algebraMap_toAlgebra] using RingHom.congr_fun g1 (X b)⟩
theorem v405338.w786356 (c : v405338 k t D) (O : Subalgebra k F) (h1 : ∀ b, t b ∈ O)
    (h2 : ∀ b, ∀ y ∈ O, D b y ∈ O) (ε : O →ₐ[k] K) {s : K} (s0 : s ≠ 0) : ∃! θ : O →ₐ[k] MvPowerSeries τ K,
      (∀ y, MvPowerSeries.constantCoeff (θ y) = ε y) ∧ ∀ b, θ ⟨_, h1 b⟩ = .C (ε ⟨_, h1 b⟩) + .C s * .X b := by
  have c' := c.v121055 O h1 h2
  refine existsUnique_of_exists_of_unique ?_ fun θ θ' u v => AlgHom.ext fun y => MvPowerSeries.ext fun d => w164810
    (P := fun d => ∀ y, MvPowerSeries.coeff d (θ y) = MvPowerSeries.coeff d (θ' y)) (fun y => by simp [u.1, v.1])
    (fun d b h y => by rw [c'.v233583 θ s0 u.2, c'.v233583 θ' s0 v.2, h]) d y
  obtain ⟨Θ, g2, w969539⟩ := c.w317477
  have w120277 := w164810 (P := fun d => ∀ y ∈ O, MvPowerSeries.coeff d (Θ y) ∈ O) (fun y u => by simpa [g2] using u) fun d b h y u => by
    rw [c.v233583 Θ one_ne_zero w969539, one_mul, div_eq_mul_inv, ← Nat.cast_add_one, ← map_natCast (algebraMap k F), ← map_inv₀]
    exact mul_mem (h _ (h2 b y u)) (O.algebraMap_mem _)
  have n : Injective (MvPowerSeries.map (σ := τ) O.val.toRingHom) := fun f g e => MvPowerSeries.ext fun d =>
    Subtype.ext (by simpa using congrArg (MvPowerSeries.coeff d) e)
  obtain ⟨θ, e⟩ := v236714 n (Θ.comp O.val).toRingHom fun y => ⟨fun d => ⟨_, w120277 d y.1 y.2⟩,
    MvPowerSeries.ext fun d => MvPowerSeries.coeff_map _ _ _⟩
  have r1 : ∀ a : K, MvPowerSeries.rescale (fun _ : τ => s) (.C a) = .C a := fun a => MvPowerSeries.ext fun d => by
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
    split_ifs with w <;> simp [w]
  have r2 : ∀ b, MvPowerSeries.rescale (fun _ : τ => s) (.X b) = .C s * .X b := fun b => MvPowerSeries.ext fun d => by
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    split_ifs with w <;> simp [w]
  refine ⟨⟨(MvPowerSeries.rescale fun _ => s).comp ((MvPowerSeries.map ε.toRingHom).comp θ), fun a => ?_⟩, fun y => ?_, fun b => ?_⟩
  · simp [show θ (algebraMap k O a) = .C (algebraMap k O a) from n ((e _).trans (by simp [MvPowerSeries.algebraMap_apply])),
      r1, MvPowerSeries.algebraMap_apply]
  · have : MvPowerSeries.constantCoeff (θ y) = y := Subtype.ext (by simpa [g2] using congrArg MvPowerSeries.constantCoeff (e y))
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (MvPowerSeries.coeff_rescale _ _ 0).trans (by simp [this])
  · simp [show θ ⟨_, h1 b⟩ = .C ⟨_, h1 b⟩ + .X b from n ((e _).trans ((w969539 b).trans (by simp))), r1, r2]
theorem v405338.w362676 (c : v405338 k t D) (O : Subalgebra k F) (h1 : ∀ b, t b ∈ O)
    (h2 : ∀ b, ∀ y ∈ O, D b y ∈ O) (ε : O →ₐ[k] K) {s : K} (s0 : s ≠ 0) : ∃! θ : O →+* MvPowerSeries τ K,
      (∀ a, θ (algebraMap k O a) = .C (algebraMap k K a)) ∧
        (∀ y, MvPowerSeries.constantCoeff (θ y) = ε y) ∧ ∀ b, θ ⟨_, h1 b⟩ = .C (ε ⟨_, h1 b⟩) + .C s * .X b :=
  let ⟨θ, h, u⟩ := c.w786356 O h1 h2 ε s0
  ⟨θ.toRingHom, ⟨fun a => (θ.commutes a).trans MvPowerSeries.algebraMap_apply, h⟩, fun θ' v => congrArg AlgHom.toRingHom
    (u ⟨θ', fun a => (v.1 a).trans MvPowerSeries.algebraMap_apply.symm⟩ v.2)⟩

end w581521.w934757
