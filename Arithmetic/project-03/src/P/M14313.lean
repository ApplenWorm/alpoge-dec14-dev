module
public import P.M90375
public import P.M30312

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

variable {p : ℕ} [hp : Fact p.Prime]

private theorem w610471 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem w051029 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem w562500 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (w610471 _) w051029
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem w785104 {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← w562500, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have w713276 : n.coeff 0 ≠ 0 := hu.ne_zero
  have w961853 : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨w961853, ?_⟩
  rw [w961853] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ w713276, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section w308999

variable {p : ℕ} [Fact p.Prime]

private theorem w589845 {S : Type} [CommRing S] (x : w300491 p (w121505 𝒞 d₀ d') S)
    {c : Bool} {t : w121505 𝒞 d₀ d'} (h : w761997 c t) :
    w923613 x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [w761997] at h
  · simp only [w761997] at h
    subst h
    cases c' <;> simp [w923613, w761997, den]
  · simp [w761997] at h

private theorem w973856 {S : Type} [Field S] [CharP S p] (x : w300491 p (w121505 𝒞 d₀ d') S)
    {c : Bool} {t : w121505 𝒞 d₀ d'} (h : w761997 c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (w923613 x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (w923613 x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := w785104 (x (den c)) hu
  rw [w589845 x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [w562500, h0, h1]
  ring

end w308999

section w112445

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem w778340 (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end w112445

section w753415

variable {p : ℕ} [Fact p.Prime]

private theorem v976259 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right]
    intro hk
    exact h (hk ▸ k.2)

private theorem w849074 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, v976259]
  split_ifs <;> first | omega | simp

private theorem w517687 (c : Bool) :
    (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem w006087 {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem w061412 {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem w880527 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (w573381 : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := w573381 k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (w080701.w702044 p) S]

private def w301683 (c : Bool) (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S) :
    Subring (w433030 𝒞 d₀ d') :=
  RingHom.eqLocus ((w734821 (w080701.w702044 p) c x r).toRingHom.comp
    (w009719 (w080701.w702044 p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (w335304 x))

private theorem w124494 {c : Bool} {x : w300491 p (w121505 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : w121505 𝒞 d₀ d'} (ht : w761997 c t) :
    X t ∈ w301683 c x r := by
  change (w734821 (w080701.w702044 p) c x r) (w009719 (w080701.w702044 p) c (X t)) =
    WittVector.constantCoeff (w335304 x (X t))
  rw [w009719, eval₂Hom_X', ite_eq_left ht, w885687, w158719, w670252, map_mul, w734821,
    aeval_X, aeval_X, w335304, eval₂Hom_X', WittVector.constantCoeff_apply,
    (w973856 x ht hu).1]
  rfl

end w753415

section w644513

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (w080701.w702044 p) S]

omit [CharP S p] in
private theorem w724194 {c : Bool} {x : w300491 p (w121505 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (w433030 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (w301683 c x r).subtype)
    (w : w815303 𝒞 d₀ d' (w080701.w702044 p))
    (s : S) (hw : w734821 (w080701.w702044 p) c x r w = s) :
    w734821 (w080701.w702044 p) c x r ((h.map (w009719 (w080701.w702044 p) c)).eval w) =
      ((h.map (w335304 x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := w006087 hh
  have h1 : w734821 (w080701.w702044 p) c x r ((h.map (w009719 (w080701.w702044 p) c)).eval w) =
      ((h.map (w009719 (w080701.w702044 p) c)).map
        (w734821 (w080701.w702044 p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (w009719 (w080701.w702044 p) c))
      (w734821 (w080701.w702044 p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem w118394 {c : Bool} {x : w300491 p (w121505 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → w121505 𝒞 d₀ d')
    (ht : ∀ k, w761997 c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : w433030 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (w301683 c x r).subtype :=
  w880527 _ _ fun k => ⟨⟨X (t k), w124494 r hu (ht k)⟩, rfl⟩

end w644513

section w862405

variable {p : ℕ} [Fact p.Prime]

private theorem w639144 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem w009357 {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem v984640 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (w080701.w702044 p) S]

private theorem w005842 {c : Bool} (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : w121505 𝒞 d₀ d'} (ht : w761997 c t) :
    w734821 (w080701.w702044 p) c x r (w885687 (w080701.w702044 p) t) = (w923613 x t).coeff 0 := by
  rw [(w973856 x ht hu).1, w885687, w158719, w670252, map_mul, w734821, aeval_X, aeval_X]
  rfl

private theorem w571839 {c : Bool} (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : w121505 𝒞 d₀ d'} (ht : w761997 c t) :
    w734821 (w080701.w702044 p) c x r (w985534 (w080701.w702044 p) p c t) = (w923613 x t).coeff 1 := by
  rw [(w973856 x ht hu).2, w985534, w158719, w158719, w158719, w670252]
  simp only [map_sub, map_mul, map_pow, w734821, aeval_X]
  rfl

private theorem w171511 {c : Bool} (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    w734821 (w080701.w702044 p) c x r (w178329 (𝒞 := 𝒞) (d' := d') (w080701.w702044 p) c k) =
      (((w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).coeff k).coeff 0 ∧
    w734821 (w080701.w702044 p) c x r (w738189 (𝒞 := 𝒞) (d' := d') (w080701.w702044 p) p c k) =
      (((w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, w335294, w849074, w178329, w738189]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [w335304, eval₂Hom_X']
    exact ⟨w005842 x r hu rfl, w571839 x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem w189230 {c : Bool} (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    w734821 (w080701.w702044 p) c x r (w092093 (d' := d') (w080701.w702044 p) c a k) =
      (((w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (w335304 x)).coeff k).coeff 0 ∧
    w734821 (w080701.w702044 p) c x r (w599147 (d' := d') (w080701.w702044 p) p c a k) =
      (((w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (w335304 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, w196977, v976259, w092093, w599147]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [w335304, eval₂Hom_X']
    exact ⟨w005842 x r hu rfl, w571839 x r hu rfl⟩
  · simp [dite_eq_right h]

end w862405

section Homogenize

private theorem w738619 {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : v129527 K dep)
    (hP : ∀ m ∈ P.support, w387427 m ≤ g) (B : S) (z : v973332 dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (w830013 K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [w830013, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : v973332 dep ⊕ Unit)) ^ k) = B ^ w387427 m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, w387427, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ w387427 m * B ^ (g - w387427 m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem w304066 {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth} (hP : 𝒞.w103428 p g e b P)
    {S : Type} [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (w775088 : ∀ i, w335304 x (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval ρ = 0) :
    w734821 (w080701.w702044 p) c x (ρ.coeff 0) (w328949 (w080701.w702044 p) p g a b a₀ c P) =
      w521261 g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  set φ := w734821 (w080701.w702044 p) c x (ρ.coeff 0) with hφ
  have w432456 : φ (w880971 (w080701.w702044 p)) = ρ.coeff 0 := by
    rw [hφ, w734821, w880971, aeval_X]
    rfl
  set w456816 := ((w114471 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval ρ with w770157
  have hprim : w114471 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (w301683 c x (ρ.coeff 0)).subtype :=
    w118394 hu _ fun _ => rfl
  have w690632 : φ (w699091 (w080701.w702044 p) c) = w456816.coeff 0 := by
    rw [w699091, w724194 hprim _ _ w432456, w778340]
  have w150628 : w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (w301683 c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (w118394 hu _ fun _ => rfl)
  have hA : φ (w609203 (w080701.w702044 p) c) =
      ((Polynomial.derivative ((w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x))).eval
        w456816).coeff 0 := by
    rw [w609203, w724194 (w061412 _ w150628) _ _ w690632,
      w778340 (Polynomial.derivative ((w335294 c).map (w335304 x))) w456816,
      Polynomial.derivative_map]
  have w506251 : ((w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval w456816 = 0 := by
    set M := (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x) with hM
    set Q := ((w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (w114471 c)).map (w335304 x)
      with hQ
    have w426712 : M.Monic := (w517687 c).map _
    have w588167 : M.natDegree = d' := by
      rw [hM, (w517687 c).natDegree_map, w026991, w009357]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := w775088 (Sum.inl ⟨k, hk⟩)
        rw [w026056, w208096, w167703, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (w517687 c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ w426712) ?_
        rw [Polynomial.degree_eq_natDegree w426712.ne_zero, w588167]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have w004456 : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at w004456
  have hy : ∀ a, w322904 c x ρ (Sum.inl a) =
      ((w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (w335304 x)).eval w456816 := by
    intro a
    simp only [w322904, w650741, Sum.elim_inl, w130527, w196977, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, w770157]
  have w264596 : ∀ a, w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (w301683 c x (ρ.coeff 0)).subtype :=
    fun a => w118394 hu _ fun _ => rfl
  have w970169 : ∀ a, φ (w328979 (w080701.w702044 p) c a) = (w322904 c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [w328979, w724194 (w264596 a) _ _ w690632, hy,
      w778340 ((w196977 c a).map (w335304 x)) w456816]
  have w823851 : ∀ a, φ (w752343 (w080701.w702044 p) p c a) =
      φ (w609203 (w080701.w702044 p) c) ^ p * (w322904 c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, w107972⟩ := Classical.choose_spec (w409066 d₀ p)
    set w333408 := (w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)
    set hW := (w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (w335304 x) with w187950
    have hcd : w333408.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [w335294, w009357])
    have w061861 : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (v984640 _ _)
    have w382967 := w107972 S w333408 w456816 hcd
    have w766643 := w107972 S hW w456816 w061861
    rw [w506251, WittVector.zero_coeff] at w382967
    have hD : φ (((Polynomial.derivative (w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (w009719 (w080701.w702044 p) c)).eval (w699091 (w080701.w702044 p) c)) =
        ((Polynomial.derivative hW).eval w456816).coeff 0 := by
      rw [w724194 (w061412 _ (w264596 a)) _ _ w690632,
        w778340 (Polynomial.derivative hW) w456816, w187950, Polynomial.derivative_map]
    have w380577 : φ (w989678 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (w080701.w702044 p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (w333408.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (w333408.coeff k).coeff 1)) fun _ => w456816.coeff 0)
          (Classical.choose (w409066 d₀ p)) := by
      rw [w989678, w112529]
      refine (w639144 (φ : w815303 𝒞 d₀ d' (w080701.w702044 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (w409066 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (w171511 x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (w171511 x (ρ.coeff 0) hu k).2
      · simpa using w690632
    have w400296 : φ (w570452 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (w080701.w702044 p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => w456816.coeff 0)
          (Classical.choose (w409066 d₀ p)) := by
      rw [w570452, w112529]
      refine (w639144 (φ : w815303 𝒞 d₀ d' (w080701.w702044 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (w409066 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (w189230 x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (w189230 x (ρ.coeff 0) hu a k).2
      · simpa using w690632
    rw [w752343, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, w380577, w400296, hA, hy a]
    linear_combination (-(((Polynomial.derivative w333408).eval w456816).coeff 0 ^ p)) * w766643 +
      (((Polynomial.derivative hW).eval w456816).coeff 0 ^ p) * w382967
  have w539582 : ∀ j,
      φ (w163114 (w080701.w702044 p) c j) = (w322904 c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [w163114, w724194
      (h := w591450 fun k => X (w744859 c j k))
      (w118394 hu (fun k => w744859 c j k) fun _ => rfl) _ _ w432456,
      ← w778340]
    rfl
  have w358853 : ∀ f, φ (w855846 (w080701.w702044 p) c f) =
      (((w252135 c f).map (w335304 x)).eval ρ).coeff 0 := by
    intro f
    rw [w855846, w724194
      (h := w252135 c f)
      (w118394 hu (fun k => w723223 c f k) fun _ => rfl) _ _ w432456,
      w778340]
  have hhom : ∀ f,
      φ (aeval (w523346 (w080701.w702044 p) p c) (w830013 (w080701.w702044 p) g (P f))) =
        φ (w609203 (w080701.w702044 p) c) ^ (p * g) *
          ev (w080701.w702044 p) 𝒞.depth (w322904 c x ρ) (P f) := by
    intro f
    have w795580 : ∀ m ∈ (P f).support, w387427 m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : v973332 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : w387427 m = Finsupp.weight (fun v : v973332 𝒞.depth => v.1.2) m := by
        rw [w387427, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (w523346 (d₀ := d₀) (d' := d') (w080701.w702044 p) p c i)) =
        Sum.elim (fun v => (φ (w609203 (w080701.w702044 p) c) ^ p) ^ v.1.2 *
          (w322904 c x ρ v.1.1).coeff v.1.2) fun _ => φ (w609203 (w080701.w702044 p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then w328979 (w080701.w702044 p) c a
              else w752343 (w080701.w702044 p) p c a) =
            (φ (w609203 (w080701.w702044 p) c) ^ p) ^ 0 * (w322904 c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, w970169, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then w328979 (w080701.w702044 p) c a
              else w752343 (w080701.w702044 p) p c a) =
            (φ (w609203 (w080701.w702044 p) c) ^ p) ^ 1 * (w322904 c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, w823851, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (w163114 (w080701.w702044 p) c j) =
            (φ (w609203 (w080701.w702044 p) c) ^ p) ^ 0 * (w322904 c x ρ (Sum.inr j)).coeff 0
          rw [w539582, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (w609203 (w080701.w702044 p) c ^ p) = φ (w609203 (w080701.w702044 p) c) ^ p
        rw [map_pow]
    rw [hsub, w738619 g (P f) w795580, ← pow_mul]
    rfl
  have hA' : φ (w609203 (w080701.w702044 p) c) =
      (((Polynomial.derivative (w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (w335304 x)).eval
        w456816).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [w328949, map_mul, map_pow, map_pow, map_sum, w970169, w521261, ← hA']
  simp only [map_mul, map_pow, w358853, hhom,
    mul_left_comm _ (φ (w609203 (w080701.w702044 p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end w439130.w611278
