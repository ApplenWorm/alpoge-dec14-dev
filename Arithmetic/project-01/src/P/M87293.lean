import Mathlib
set_option autoImplicit false
noncomputable section
namespace w249175.P.w060384
open MvPolynomial
open Sum (inl inr elim)
variable {K : Type} [Field K]

theorem v754893 [IsAlgClosed K] (F : Type) [CommRing F] [IsDomain F] [Algebra K F] [Algebra.IsIntegral K F] : Nonempty (F →ₐ[K] K) :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId K F) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm⟩

theorem v749107 [IsAlgClosed K] (R : Type) [CommRing R] [Nontrivial R] [Algebra K R] [Algebra.FiniteType K R] : Nonempty (R →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  obtain ⟨φ⟩ := v754893 (K := K) (R ⧸ m)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K m)⟩

theorem ext [IsAlgClosed K] (R A : Type) [CommRing R] [CommRing A] [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A] [Algebra.IsIntegral R A]
    (hi : Function.Injective (algebraMap R A)) (φ : R →ₐ[K] K) : Nonempty (A →ₐ[K] K) := by
  have hm : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ fun c => ⟨algebraMap K R c, by simp⟩
  obtain ⟨Q, hQ, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hi]
    exact bot_le)
  have : Algebra.IsIntegral K (A ⧸ Q) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine IsIntegral.map_of_comp_eq (φ : R →+* K) (Ideal.Quotient.mk Q) (RingHom.ext fun r => ?_) (Algebra.IsIntegral.isIntegral (R := R) x)
    have h1 : algebraMap K R (φ r) - r ∈ Q.comap (algebraMap R A) := by
      rw [show Q.comap (algebraMap R A) = RingHom.ker φ from hc, RingHom.mem_ker]
      simp
    rw [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply] at h1
    exact Ideal.Quotient.eq.2 h1⟩
  obtain ⟨ψ⟩ := v754893 (K := K) (A ⧸ Q)
  exact ⟨ψ.comp (Ideal.Quotient.mkₐ K Q)⟩

theorem spec [IsAlgClosed K] {L : Type} [Field L] [Algebra K L] (c : Set L) (hc : c.Finite) :
    ∃ (A : Subalgebra K L) (_ : A →ₐ[K] K), c ⊆ A ∧ ∀ z : L, IsIntegral A z → z ∈ A := by
  have : Algebra.FiniteType K (Algebra.adjoin K c) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨c, hc, rfl⟩)
  obtain ⟨φ⟩ := v749107 (K := K) (Algebra.adjoin K c)
  obtain ⟨ψ⟩ := ext (K := K) (Algebra.adjoin K c) (integralClosure (Algebra.adjoin K c) L) (fun x y h => Subtype.ext (congrArg (fun z : integralClosure (Algebra.adjoin K c) L => (z : L)) h)) φ
  refine ⟨(integralClosure (Algebra.adjoin K c) L).restrictScalars K, ψ, fun x hx => ?_, fun z hz => ?_⟩
  · exact (integralClosure (Algebra.adjoin K c) L).algebraMap_mem ⟨x, Algebra.subset_adjoin hx⟩
  · exact isIntegral_trans (R := Algebra.adjoin K c) (A := integralClosure (Algebra.adjoin K c) L) z hz

theorem w131407 [IsAlgClosed K] {σ ι : Type} [Finite σ] [Fintype ι] (T : Set (MvPolynomial σ K)) (f : ι → MvPolynomial σ K)
    (h : ∀ p, (∀ P ∈ T, eval p P = 0) → ¬ ∀ i, eval p (f i) = 0) :
    ∃ G : ι → MvPolynomial σ K, ∀ p, (∀ P ∈ T, eval p P = 0) → ∑ i, eval p (G i) * eval p (f i) = 1 := by
  have top : Ideal.span T ⊔ Ideal.span (Set.range f) = ⊤ := by
    by_contra hI
    generalize w513829 : Ideal.span T ⊔ Ideal.span (Set.range f) = I at hI
    have := Ideal.Quotient.nontrivial_iff.2 hI
    obtain ⟨φ⟩ := v749107 (K := K) (MvPolynomial σ K ⧸ I)
    have e : ∀ P ∈ I, eval (fun s => φ (Ideal.Quotient.mk I (X s))) P = 0 := fun P hP => by
      have : aeval (fun s => φ (Ideal.Quotient.mk I (X s))) = φ.comp (Ideal.Quotient.mkₐ K I) := algHom_ext fun s => by simp
      refine (DFunLike.congr_fun this P).trans ?_
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]
    subst w513829
    exact h _ (fun P hP => e P (Ideal.mem_sup_left (Ideal.subset_span hP))) fun i => e _ (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 top)
  obtain ⟨G, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
  refine ⟨G, fun p hp => ?_⟩
  have a0 : eval p a = 0 := (Ideal.span_le.2 (fun P hP => hp P hP) : Ideal.span T ≤ RingHom.ker (eval p)) ha
  have := congrArg (eval p) e
  simpa [a0] using this

theorem w387345 {σ : Type} [Fintype σ] {P : MvPolynomial σ K} {n : ℕ} (hP : P.IsHomogeneous n) (c : K) (y : σ → K) : eval (c • y) P = c ^ n * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = n := by
    have := hP (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem w053718 {R R' σ : Type} [CommRing R] [CommRing R'] (j : R →+* R') (x : σ → R) (G : MvPolynomial σ R) : eval (j ∘ x) (map j G) = j (eval x G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X, Function.comp]

theorem int {A L σ ι : Type} [CommRing A] [Nontrivial A] [Field L] [Algebra A L] [Fintype ι] (μ : L) (p : σ → L)
    (hp : ∀ s, ∃ α, p s = algebraMap A L α ∨ p s = algebraMap A L α * μ) (G : ι → MvPolynomial σ A) (β : ι → L) (hβ : ∀ i, ∃ α, β i = algebraMap A L α * μ)
    (h : ∑ i, eval p (map (algebraMap A L) (G i)) * β i = 1) : IsIntegral A μ⁻¹ := by
  choose α hα using hβ
  have hμ : μ ∈ Algebra.adjoin A {μ} := Algebra.self_mem_adjoin_singleton A μ
  have m1 : ∀ P : MvPolynomial σ A, eval p (map (algebraMap A L) P) ∈ Algebra.adjoin A {μ} := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simpa only [map_add] using add_mem hP hQ
    | mul_X P s hP =>
      simp only [map_mul, map_X, eval_X]
      obtain ⟨a, ha | ha⟩ := hp s <;> rw [ha]
      · exact mul_mem hP (Subalgebra.algebraMap_mem _ a)
      · exact mul_mem hP (mul_mem (Subalgebra.algebraMap_mem _ a) hμ)
  have w066881 : ∑ i, eval p (map (algebraMap A L) (G i)) * algebraMap A L (α i) ∈ Algebra.adjoin A {μ} :=
    sum_mem fun i _ => mul_mem (m1 _) (Subalgebra.algebraMap_mem _ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at w066881
  obtain ⟨g, hg⟩ := w066881
  have e : μ * Polynomial.aeval μ g = 1 := by
    have hg' : Polynomial.aeval μ g = _ := hg
    rw [hg', ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hα]; ring
  let := invertibleOfNonzero (left_ne_zero_of_mul_eq_one e)
  have c0 : (1 - Polynomial.X * g).coeff 0 = 1 := by simp
  refine ⟨(1 - Polynomial.X * g).reverse, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero (by rw [c0]; exact one_ne_zero), c0]
  · rw [← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff, ← Polynomial.aeval_def, map_sub, map_one, map_mul, Polynomial.aeval_X, e, sub_self]

theorem v537254 [IsAlgClosed K] [Algebra K ℂ] {ι κ : Type} [Fintype ι] [Fintype κ] (S : Set (MvPolynomial (ι ⊕ κ) ℂ)) (hh : ∀ P ∈ S, ∃ n, P.IsHomogeneous n)
    (h0 : ∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ inl = 0 ∨ y ∘ inr = 0 → y = 0) : ∃ G : ι ⊕ κ → ι ⊕ κ → MvPolynomial (ι ⊕ κ) K,
    ∀ (a : ι → K) (b : κ → K) (s t : ℂ), s • (algebraMap K ℂ ∘ a) ≠ 0 → (∀ P ∈ S, P.eval (elim (s • (algebraMap K ℂ ∘ a)) (t • (algebraMap K ℂ ∘ b))) = 0) →
      ∃ l : K, l ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ ∀ k c, c * elim a (l • b) k = 1 → ∑ i, eval (c • elim a (l • b)) (G k (inl i)) * (c • elim a (l • b)) (inl i) = 1 ∧
        ∑ j, eval (c • elim a (l • b)) (G k (inr j)) * (c • elim a (l • b)) (inr j) = 1 := by
  classical
  have n0 : ∀ k (p : ι ⊕ κ → ℂ), (∀ P ∈ insert (X k - 1) S, eval p P = 0) → ¬ (p ∘ inl = 0 ∨ p ∘ inr = 0) := fun k p hp h => by
    have e := h0 p (fun P hP => hp P (Set.mem_insert_of_mem _ hP)) h
    have := hp _ (Set.mem_insert _ _)
    simp [e] at this
  choose w979360 w417284 using fun k => w131407 (insert (X k - 1) S) (fun i : ι => X (inl i)) fun p hp h => n0 k p hp (Or.inl (funext fun i => by simpa using h i))
  choose G2 w688451 using fun k => w131407 (insert (X k - 1) S) (fun j : κ => X (inr j)) fun p hp h => n0 k p hp (Or.inr (funext fun i => by simpa using h i))
  obtain ⟨A, ψ, hA, cl⟩ := spec (K := K) (⋃ k, ⋃ o, ((elim (w979360 k) (G2 k) o).coeffs : Set ℂ))
    (Set.finite_iUnion fun k => Set.finite_iUnion fun o => Finset.finite_toSet _)
  have lift : ∀ k o, ∃ P : MvPolynomial (ι ⊕ κ) A, map (algebraMap A ℂ) P = elim (w979360 k) (G2 k) o := fun k o =>
    mem_range_map_iff_coeffs_subset.2 fun x hx => ⟨⟨x, hA (Set.mem_iUnion₂.2 ⟨k, o, hx⟩)⟩, rfl⟩
  choose G hG using lift
  refine ⟨fun k o => map (ψ : A →+* K) (G k o), fun a b s t hs hS => ?_⟩
  have ht : t • (algebraMap K ℂ ∘ b) ≠ 0 := fun h => hs (funext fun i => congrFun (h0 _ hS (Or.inr h)) (inl i))
  have s0 : s ≠ 0 := fun h => hs (by rw [h, zero_smul])
  have t0 : t ≠ 0 := fun h => ht (by rw [h, zero_smul])
  have a0 : a ≠ 0 := fun h => hs (funext fun i => by simp [h])
  have w277002 : b ≠ 0 := fun h => ht (funext fun i => by simp [h])
  generalize hy : elim (s • (algebraMap K ℂ ∘ a)) (t • (algebraMap K ℂ ∘ b)) = y at hS
  have w223984 : ∀ i, y (inl i) = s * algebraMap K ℂ (a i) := fun i => by rw [← hy]; rfl
  have y2 : ∀ i, y (inr i) = t * algebraMap K ℂ (b i) := fun i => by rw [← hy]; rfl
  have id : ∀ (c : ℂ) k, c * y k = 1 → ∑ i, eval (c • y) (map (algebraMap A ℂ) (G k (inl i))) * (c • y) (inl i) = 1 ∧
      ∑ j, eval (c • y) (map (algebraMap A ℂ) (G k (inr j))) * (c • y) (inr j) = 1 := fun c k hc => by
    have : ∀ P ∈ insert (X k - 1) S, eval (c • y) P = 0 := by
      rintro P (rfl | hP)
      · simp [hc]
      · obtain ⟨n, hn⟩ := hh P hP
        rw [w387345 hn, hS P hP, mul_zero]
    simp only [hG]
    exact ⟨by simpa using w417284 k _ this, by simpa using w688451 k _ this⟩
  have al : ∀ c : K, algebraMap A ℂ (algebraMap K A c) = algebraMap K ℂ c := fun c => rfl
  have m1 : (s / t)⁻¹ ∈ A := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 w277002
    have hj' : algebraMap K ℂ (b j) ≠ 0 := (map_ne_zero _).2 hj
    have q : ∀ i, ((t * algebraMap K ℂ (b j))⁻¹ • y) (inl i) = algebraMap A ℂ (algebraMap K A (a i / b j)) * (s / t) := fun i => by
      rw [al, map_div₀, Pi.smul_apply, w223984, smul_eq_mul]
      field_simp
    refine cl _ (int (s / t) _ ?_ _ _ (fun i => ⟨_, q i⟩) (id (t * algebraMap K ℂ (b j))⁻¹ (inr j) (by rw [y2, inv_mul_cancel₀ (mul_ne_zero t0 hj')])).1)
    rintro (i | i)
    · exact ⟨_, Or.inr (q i)⟩
    · refine ⟨algebraMap K A (b i / b j), Or.inl ?_⟩
      rw [al, map_div₀, Pi.smul_apply, y2, smul_eq_mul]
      field_simp
  have w066881 : (t / s)⁻¹ ∈ A := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 a0
    have hj' : algebraMap K ℂ (a j) ≠ 0 := (map_ne_zero _).2 hj
    have q : ∀ i, ((s * algebraMap K ℂ (a j))⁻¹ • y) (inr i) = algebraMap A ℂ (algebraMap K A (b i / a j)) * (t / s) := fun i => by
      rw [al, map_div₀, Pi.smul_apply, y2, smul_eq_mul]
      field_simp
    refine cl _ (int (t / s) _ ?_ _ _ (fun i => ⟨_, q i⟩) (id (s * algebraMap K ℂ (a j))⁻¹ (inl j) (by rw [w223984, inv_mul_cancel₀ (mul_ne_zero s0 hj')])).2)
    rintro (i | i)
    · refine ⟨algebraMap K A (a i / a j), Or.inl ?_⟩
      rw [al, map_div₀, Pi.smul_apply, w223984, smul_eq_mul]
      field_simp
    · exact ⟨_, Or.inr (q i)⟩
  rw [inv_div] at m1 w066881
  obtain ⟨Λ, Λ', hΛ, inv⟩ : ∃ Λ Λ' : A, algebraMap A ℂ Λ = t / s ∧ Λ' * Λ = 1 := ⟨⟨_, m1⟩, ⟨_, w066881⟩, rfl, Subtype.ext (by
    change s / t * (t / s) = 1
    field_simp)⟩
  have w702372 : ψ Λ ≠ 0 := right_ne_zero_of_mul_eq_one (a := ψ Λ') (by rw [← map_mul, inv, map_one])
  refine ⟨ψ Λ, w702372, a0, w277002, fun k c hc => ?_⟩
  obtain ⟨w, w247127, w187560, c', w850106⟩ : ∃ w : ι ⊕ κ → A, (∀ o, ψ (w o) = elim a (ψ Λ • b) o) ∧ (∀ o, algebraMap A ℂ (w o) = s⁻¹ * y o) ∧ ∃ c', c' * w k = 1 := by
    refine ⟨elim (fun i => algebraMap K A (a i)) fun j => Λ * algebraMap K A (b j), ?_, ?_, ?_⟩
    · rintro (i | i) <;> simp
    · rintro (i | i)
      · rw [Sum.elim_inl, al, w223984]
        field_simp
      · rw [Sum.elim_inr, map_mul, al, y2, hΛ]
        field_simp
    · have nz := right_ne_zero_of_mul_eq_one hc
      rcases k with i | i
      · exact ⟨algebraMap K A (a i)⁻¹, by rw [Sum.elim_inl, ← map_mul, inv_mul_cancel₀ (show a i ≠ 0 from nz), map_one]⟩
      · refine ⟨Λ' * algebraMap K A (b i)⁻¹, ?_⟩
        rw [Sum.elim_inr, mul_mul_mul_comm, inv, ← map_mul, inv_mul_cancel₀ (right_ne_zero_of_mul (show ψ Λ * b i ≠ 0 from nz)), map_one, mul_one]
  have e1 : ψ c' = c := by
    have := congrArg ψ w850106
    rw [map_mul, w247127, map_one, ← hc] at this
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hc) this
  have e2 : c • elim a (ψ Λ • b) = (ψ : A →+* K) ∘ (c' • w) := funext fun o => by
    change c * _ = ψ (c' * w o)
    rw [map_mul, e1, w247127]
  have w694113 : (algebraMap A ℂ c' * s⁻¹) • y = algebraMap A ℂ ∘ (c' • w) := funext fun o => by
    change _ * y o = algebraMap A ℂ (c' * w o)
    rw [map_mul, w187560, mul_assoc]
  have := id (algebraMap A ℂ c' * s⁻¹) k (by rw [mul_assoc, ← w187560, ← map_mul, w850106, map_one])
  rw [w694113] at this
  rw [e2]
  have tr : ∀ (I : Type) [Fintype I] (u : I → ι ⊕ κ), ∑ i, eval (algebraMap A ℂ ∘ (c' • w)) (map (algebraMap A ℂ) (G k (u i))) * (algebraMap A ℂ ∘ (c' • w)) (u i) = 1 →
      ∑ i, eval ((ψ : A →+* K) ∘ (c' • w)) (map (ψ : A →+* K) (G k (u i))) * ((ψ : A →+* K) ∘ (c' • w)) (u i) = 1 := fun I _ u h => by
    simp only [w053718, Function.comp_apply, ← map_mul, ← map_sum] at h ⊢
    rw [(map_eq_one_iff _ Subtype.val_injective).1 h, map_one]
  exact ⟨tr ι inl this.1, tr κ inr this.2⟩

open Classical in
theorem w356495 (v : AbsoluteValue K ℝ) {I : Type} [Fintype I] (f : I → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, v (f x) ≤ B) :
    v (∑ x, f x) ≤ (if IsNonarchimedean v then 1 else ((Fintype.card I + 1 : ℕ) : ℝ)) * B := by
  split_ifs with w573381
  · rw [one_mul]
    refine Finset.sum_induction f (fun x => v x ≤ B) (fun a b ha hb => (w573381 a b).trans (max_le ha hb)) (by simpa using hB) fun x _ => h x
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun x _ => h x).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    push_cast
    linarith

open Classical in
theorem w596958 (v : AbsoluteValue K ℝ) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ K) (D : Finset (σ →₀ ℕ))
    (hD : ∀ k i, (G k i).support ⊆ D) {Z : ℝ} (w512847 : 0 ≤ Z) (hc : ∀ k i (m : D), v ((G k i).coeff m) ≤ Z) (p : σ → K) (hp : p ≠ 0)
    (h : ∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) :
    ⨆ s, v (p s) ≤ (if IsNonarchimedean v then 1 else ((Fintype.card (ι × D) + 1 : ℕ) : ℝ)) * (⨆ i, v (p (u i))) * Z := by
  obtain ⟨w450000, w532320⟩ := Function.ne_iff.1 hp
  have : Nonempty σ := ⟨w450000⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun s => v (p s)
  have M : 0 < v (p k) := (v.pos w532320).trans_le (hk w450000)
  have w794211 : p k ≠ 0 := v.pos_iff.1 M
  have e := h k (p k)⁻¹ (inv_mul_cancel₀ w794211)
  have w314287 : 0 ≤ ⨆ i, v (p (u i)) := Real.iSup_nonneg fun i => v.nonneg _
  have w972854 : ∀ s, v (((p k)⁻¹ • p) s) = (v (p k))⁻¹ * v (p s) := fun s => by rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
  generalize (p k)⁻¹ • p = q at e w972854
  have e' : ∑ x : ι × D, ((G k x.1).coeff x.2 * ∏ s, q s ^ x.2.1 s) * q (u x.1) = 1 := by
    rw [Fintype.sum_prod_type, ← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ m : D, ((G k i).coeff m * ∏ s, q s ^ m.1 s) * q (u i) = _
    rw [← Finset.sum_mul, Finset.sum_coe_sort D fun m => (G k i).coeff m * ∏ s, q s ^ m s, eval_eq',
      Finset.sum_subset (hD k i) fun m _ hm => by rw [notMem_support_iff.1 hm, zero_mul]]
  have b := w356495 v (fun x : ι × D => ((G k x.1).coeff x.2 * ∏ s, q s ^ x.2.1 s) * q (u x.1)) (B := Z * 1 * ((v (p k))⁻¹ * ⨆ i, v (p (u i)))) (by positivity) fun x => by
    rw [map_mul, map_mul, w972854]
    refine mul_le_mul (mul_le_mul (hc _ _ _) ?_ (v.nonneg _) w512847)
      (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => v (p (u i))) (Finite.bddAbove_range _) x.1) (by positivity)) (by positivity) (by positivity)
    rw [map_prod]
    refine Finset.prod_le_one₀ (fun s _ => v.nonneg _) fun s _ => ?_
    rw [map_pow]
    refine pow_le_one₀ (v.nonneg _) ?_
    rw [w972854]
    exact (inv_mul_le_iff₀ M).2 (by simpa using hk s)
  rw [e', map_one] at b
  refine (ciSup_le hk).trans ?_
  have := mul_le_mul_of_nonneg_left b M.le
  refine (mul_one _).symm.trans_le (this.trans_eq ?_)
  field_simp
end w249175.P.w060384
