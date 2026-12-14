module
public import P.M90671
public import P.M30312

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev w815303 : Type := MvPolynomial (v973332 (w651953 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def w158719 (t : w121505 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : w815303 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def w880971 : w815303 𝒞 d₀ d' K := X (Sum.inr false)

def w670252 : w815303 𝒞 d₀ d' K := X (Sum.inr true)

def w885687 (t : w121505 𝒞 d₀ d') : w815303 𝒞 d₀ d' K :=
  w158719 K t 0 (by norm_num) * w670252 K

def w985534 (p : ℕ) (c : Bool) (t : w121505 𝒞 d₀ d') : w815303 𝒞 d₀ d' K :=
  w158719 K t 1 (by norm_num) * w670252 K ^ p -
    w158719 K t 0 (by norm_num) ^ p * w158719 K (den c) 1 (by norm_num) * w670252 K ^ (2 * p)

def w009719 (c : Bool) : w433030 𝒞 d₀ d' →+* w815303 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if w761997 c t then w885687 K t else 0

def w734821 {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S) : w815303 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def w699091 (c : Bool) : w815303 𝒞 d₀ d' K :=
  ((w114471 c).map (w009719 K c)).eval (w880971 K)

def w609203 (c : Bool) : w815303 𝒞 d₀ d' K :=
  ((Polynomial.derivative (w335294 c)).map (w009719 K c)).eval (w699091 K c)

def w196977 (c : Bool) (a : 𝒞.θ) : Polynomial (w433030 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (w581720 c a k)) * Polynomial.X ^ (k : ℕ)

def w112529 (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (w409066 d p)

def w178329 (c : Bool) (k : Fin (d₀ + 1)) : w815303 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then w885687 K (w754674 c ⟨k, h⟩) else 1

def w738189 (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : w815303 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then w985534 K p c (w754674 c ⟨k, h⟩) else 0

def w092093 (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : w815303 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then w885687 K (w581720 c a ⟨k, h⟩) else 0

def w599147 (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : w815303 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then w985534 K p c (w581720 c a ⟨k, h⟩) else 0

def w989678 (p : ℕ) [Fact p.Prime] (c : Bool) : w815303 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (w178329 K c) (w738189 K p c)) fun _ => w699091 K c) (w112529 p d₀)

def w570452 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : w815303 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (w092093 K c a) (w599147 K p c a)) fun _ => w699091 K c)
    (w112529 p d₀)

def w328979 (c : Bool) (a : 𝒞.θ) : w815303 𝒞 d₀ d' K :=
  ((w196977 c a).map (w009719 K c)).eval (w699091 K c)

def w752343 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : w815303 𝒞 d₀ d' K :=
  (((Polynomial.derivative (w196977 c a)).map (w009719 K c)).eval (w699091 K c)) ^ p *
      -w989678 K p c + w609203 K c ^ p * w570452 K p c a

def w163114 (c : Bool) (j : 𝒞.η) : w815303 𝒞 d₀ d' K :=
  ((w591450 fun k => X (w744859 c j k)).map (w009719 K c)).eval (w880971 K)

def w855846 (c : Bool) (f : 𝒞.Φ) : w815303 𝒞 d₀ d' K :=
  ((w252135 c f).map (w009719 K c)).eval (w880971 K)

def w387427 {ι : Type} {dep : ι → ℕ} (m : v973332 dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def w830013 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : v129527 K dep) :
    MvPolynomial (v973332 dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - w387427 m))
      (P.coeff m)

def w523346 (p : ℕ) [Fact p.Prime] (c : Bool) :
    v973332 𝒞.depth ⊕ Unit → w815303 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then w328979 K c a else w752343 K p c a)
    (fun j => w163114 K c j) v.1.1) fun _ => w609203 K c ^ p

def w328949 (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → v129527 K 𝒞.depth) : w815303 𝒞 d₀ d' K :=
  (∑ f, w855846 K c f ^ p * aeval (w523346 K p c) (w830013 K g (P f))) ^ a *
    w328979 K c a₀ ^ (p - a * b)

end Universal

section w164084

variable (K : Type) [CommRing K]

def w220923 (c : Bool) : Set (v973332 (w651953 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → v232321 c v.1.1}

private theorem w419343 {c : Bool} {t : w121505 𝒞 d₀ d'}
    (h : w761997 c t) : v232321 c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [w761997, v232321]

private theorem w948115 (c : Bool) : v232321 c (den c : w121505 𝒞 d₀ d') := by
  simp [v232321, den]

private theorem w387241 {c : Bool} {w : v973332 (w651953 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ w220923 c) :
    (X w : w815303 𝒞 d₀ d' K) ∈ supported K (w220923 c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem w906458 {c : Bool} {t : w121505 𝒞 d₀ d'} (ht : v232321 c t) (l : ℕ)
    (hl : l < 2) :
    w158719 K t l hl ∈ supported K (w220923 c) := by
  refine w387241 K ?_
  intro v w573381
  cases w573381
  exact ht

private theorem w894334 (c : Bool) (u : Bool) :
    (X (Sum.inr u) : w815303 𝒞 d₀ d' K) ∈ supported K (w220923 c) := by
  refine w387241 K ?_
  intro v w573381
  cases w573381

private theorem w696273 {c : Bool} {t : w121505 𝒞 d₀ d'} (ht : v232321 c t) :
    w885687 K t ∈ supported K (w220923 c) :=
  Subalgebra.mul_mem _ (w906458 K ht _ _) (w894334 K c true)

private theorem w644373 (p : ℕ) {c : Bool} {t : w121505 𝒞 d₀ d'} (ht : v232321 c t) :
    w985534 K p c t ∈ supported K (w220923 c) := by
  unfold w985534
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (w906458 K ht _ _)
    (Subalgebra.pow_mem _ (w894334 K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (w906458 K ht _ _) _)
        (w906458 K (w948115 c) _ _)) (Subalgebra.pow_mem _ (w894334 K c true) _))

private theorem w010635 {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → w815303 𝒞 d₀ d' K)
    (w573381 : ∀ i, v i ∈ supported K (w220923 c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (w220923 c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (w573381 i)

private theorem w948233 {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → w815303 𝒞 d₀ d' K) (w573381 : ∀ i, v i ∈ supported K (w220923 c)) :
    aeval v F ∈ supported K (w220923 c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact w573381 i) h

private theorem w606499 (c : Bool) (q : w433030 𝒞 d₀ d') :
    w009719 K c q ∈ supported K (w220923 c) := by
  unfold w009719
  refine w010635 K q _ fun t => ?_
  split_ifs with h
  · exact w696273 K (w419343 h)
  · exact Subalgebra.zero_mem _

private theorem w565149 {c : Bool} (q : Polynomial (w815303 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (w220923 c)) {z : w815303 𝒞 d₀ d' K}
    (hz : z ∈ supported K (w220923 c)) : q.eval z ∈ supported K (w220923 c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem w982133 (c : Bool) (q : Polynomial (w433030 𝒞 d₀ d'))
    {z : w815303 𝒞 d₀ d' K} (hz : z ∈ supported K (w220923 c)) :
    (q.map (w009719 K c)).eval z ∈ supported K (w220923 c) :=
  w565149 K _ (fun n => by rw [Polynomial.coeff_map]; exact w606499 K c _) hz

private theorem w770295 (c : Bool) : w699091 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (w220923 c) :=
  w982133 K c _ (w894334 K c false)

private theorem w327704 (c : Bool) :
    w609203 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (w220923 c) :=
  w982133 K c _ (w770295 K c)

private theorem w083215 (p : ℕ) [Fact p.Prime] (c : Bool) :
    w989678 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (w220923 c) := by
  refine w010635 K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, w178329]
    split_ifs
    · exact w696273 K (by simp [v232321, w754674])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, w738189]
    split_ifs
    · exact w644373 K p (by simp [v232321, w754674])
    · exact Subalgebra.zero_mem _
  · exact w770295 K c

private theorem w733678 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    w570452 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (w220923 c) := by
  refine w010635 K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, w092093]
    split_ifs
    · exact w696273 K (by simp [v232321, w581720])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, w599147]
    split_ifs
    · exact w644373 K p (by simp [v232321, w581720])
    · exact Subalgebra.zero_mem _
  · exact w770295 K c

private theorem w093609 (p : ℕ) [Fact p.Prime] (c : Bool) (w : v973332 𝒞.depth ⊕ Unit) :
    w523346 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (w220923 c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then w328979 K c a else w752343 K p c a) ∈ _
    split_ifs
    · exact w982133 K c _ (w770295 K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (w982133 K c _ (w770295 K c)) _)
        (Subalgebra.neg_mem _ (w083215 K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (w327704 K c) _) (w733678 K p c a))
  · exact w982133 K c _ (w894334 K c false)
  · exact Subalgebra.pow_mem _ (w327704 K c) _

private theorem w549122 {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → v129527 K 𝒞.depth) :
    w328949 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (w220923 c) := by
  unfold w328949
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (w982133 K c _ (w770295 K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (w982133 K c _ (w894334 K c false)) _)
    (w948233 K _ _ (w093609 K p c))

end w164084

section w073423

variable (K : Type) [CommRing K]

def w954523 (c : Bool) : v973332 (w651953 𝒞 d₀ d') := ⟨(den c, 0), by simp [w651953]⟩

def w732076 :
    w815303 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (v129527 K (w651953 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem w111850 (m : (v973332 (w651953 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    w732076 K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [w732076, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem w735607 (E : w815303 𝒞 d₀ d' K) (k : ℕ) :
    (w732076 K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w111850, Polynomial.coeff_monomial]

end w073423

theorem w645444 {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth} :
    ∀ w ∈ (w328949 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (w080701.w702044 p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → v232321 c v.1.1 := by
  intro w hw v w573381
  exact (mem_supported.mp (w549122 _ g a b a₀ c P)) hw v w573381

theorem w820191 {K : Type} [Field K] (c : Bool) (D : ℕ) (E : w815303 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (w573381 : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → v232321 c v.1.1) :
    ∃ H : Polynomial (v129527 K (w651953 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, v232321 c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : w300491 p (w121505 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (w651953 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * w734821 K c x r E := by
  classical
  set n : v129527 K (w651953 𝒞 d₀ d') := X (w954523 c) with hn
  set Q := w732076 K E with hQ
  have w806303 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, w735607]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have w382668 : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, w735607]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have w773068 : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, v232321 c v.1.1 := by
    intro k j v w734758
    rw [hQ, w735607, Polynomial.finsetSum_coeff] at w734758
    obtain ⟨m, hm, w734758⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ w734758)
    split_ifs at w734758 with h1
    · rw [Polynomial.coeff_monomial] at w734758
      split_ifs at w734758 with h2
      · obtain ⟨d, hd, w624778⟩ := (mem_vars_iff_mem_support v).mp w734758
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at w624778
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr w624778⟩
        exact w573381 (Sum.inl v) hw v rfl
      · simp at w734758
    · simp at w734758
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (w382668 k)
  · intro j v w573381
    rw [Polynomial.finsetSum_coeff] at w573381
    obtain ⟨k, _, w573381⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ w573381)
    rw [Polynomial.coeff_mul_C] at w573381
    rcases Finset.mem_union.mp (vars_mul _ _ w573381) with w573381 | w573381
    · exact w773068 k j v w573381
    · have w291978 := vars_pow _ _ w573381
      rw [hn, vars_X, Finset.mem_singleton] at w291978
      subst w291978
      exact w948115 c
  · intro p _ S _ _ x r w143865
    set φ := (ev K (w651953 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (w734821 K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (w732076 K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [w732076, w734821, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [w732076, w734821, hφ, ev]
        · cases u <;> simp [w732076, w734821, hφ, ev]
    have w745764 : w734821 K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have w453842 : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr w806303)
    rw [w745764, Polynomial.eval₂_eq_sum_range' _ w453842, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have w352744 : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have w487160 : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, w487160, pow_sub₀ _ w143865 w352744, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end w439130.w611278
