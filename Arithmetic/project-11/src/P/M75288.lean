import P.M31974
import P.M30697

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial w548559 w357961.w560388.w846893 w439130.V.w618655
open w820376.w057328.w923257

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem w286675 {κ S : Type} [CommRing S] {t : ℕ} {P : v129527 S fun _ : κ => m + 1} :
    P ∈ w873292 p m κ S t ↔ w652623 p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem w444995 {μ ν Ω : Type} [Field Ω] (q : v129527 Ω fun _ : μ => m + 1) :
    w829913 p m μ ν Ω (rename (w830959 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (w830959 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [w829913]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [w829913, aeval_X]
    simp [w830959]

private theorem w436036 {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (w829913 p m μ ν Ω).toRingHom
        (w357961.w560388.w846893.w317477 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (w357961.w560388.w846893.w317477 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [w548559.w704070, WittVector.map_coeff, WittVector.map_coeff]
  simp only [w357961.w560388.w846893.w317477, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w829913]
    erw [aeval_X]
    rfl
  · simp

private theorem w736000 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem w656950 {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : w300491 p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (w759676.w092630 p K z f) = w759676.w092630 p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [w759676.w092630, coe_eval₂Hom]
  rw [eval₂_comp_left, w736000, hφ]
  rfl

omit [Fact p.Prime] in
private theorem w914347 {μ ν Ω : Type} [Field Ω] (b : v174850 fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    w829913 p m μ ν Ω (monomial b c) = Polynomial.monomial (w670968 p m b) (monomial b c) := by
  classical
  rw [w829913, aeval_monomial, monomial_eq, w670968, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem w534130 {μ ν Ω : Type} [Field Ω] (P : v129527 Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : v174850 fun _ : μ ⊕ ν => m + 1) :
    ((w829913 p m μ ν Ω P).coeff k).coeff a = if w670968 p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [w914347, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : w670968 p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem w338560 {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : w300491 p ι (v129527 Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, w652623 p m t ((w759676.w092630 p K x₀ f).coeff r)) :
    (w759676.w092630 p K
        (fun l => WittVector.map (rename (w830959 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        w317477 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      w552253 p m μ ν Ω t (p ^ j) := by
  classical
  set R := v129527 Ω fun _ : μ ⊕ ν => m + 1
  set w876644 : (v129527 Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (w830959 (m := m) (ν := ν))
  set x₁ : w300491 p ι R := fun l => WittVector.map w876644.toRingHom (x₀ l) with hx₁
  set y : w300491 p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    w317477 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have w844814 : (w829913 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change w829913 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : w876644.toRingHom.comp (algebraMap K (v129527 Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [w876644, IsScalarTower.algebraMap_apply K Ω R]
  have w167635 : (fun l => WittVector.map (w829913 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact w444995 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, w436036,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (w829913 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [w829913, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (w829913 p m μ ν Ω).toRingHom (w759676.w092630 p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [w656950 _ w844814, ← w167635]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact w920934 _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map w876644.toRingHom (w759676.w092630 p K x₀ f)) := by
    rw [w656950 _ hRK, w656950 _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (w873292 p m (μ ⊕ ν) Ω t)
  have w665042 : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (w286675.2 (w937465 (hx₀ r (hr.trans hj))))
  have w407423 : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, w054114 _ _ _ w665042,
      WittVector.map_coeff, w548559.w704070]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, w407423, sub_self]
  have w638418 : B.coeff j = w829913 p m μ ν Ω ((w759676.w092630 p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [w464926]
  intro a ha
  rcases le_or_gt (p ^ j) (w670968 p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := w534130 (p := p) ((w759676.w092630 p K (x₁ + y) f).coeff j) (w670968
      p m a) a
  simp only [ite_true] at hc
  have hk : (w829913 p m μ ν Ω ((w759676.w092630 p K (x₁ + y) f).coeff j)).coeff (w670968 p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (w670968 p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', w638418]
    simp [not_le.2 hlt]
  have hab : w652623 p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (w670968 p m a)) :=
    w286675.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem w924672 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : w300491 p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (w759676.w092630 p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, w759676.w092630,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem w958286 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) Ω) (h0 : ∀ i, (w759676.w092630 p K x (ρ i)).coeff 0 = 0)
    (w513829 : (w759676.w092630 p K x (v882934 ρ)).coeff 0 ≠ 0) :
    w991101 (Finset.univ.map Function.Embedding.inl)
      (fun i => (w338984 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v w573381 hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [w338984, w924672] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (w759676.w092630 p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have w557112 : N.det ≠ 0 := by
      have h1 : φ (v882934 ρ) = N.det := by
        rw [v882934, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using w513829
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [w338984, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        w924672] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => w573381 _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero w557112 hN
    funext l
    cases l with
    | inl s => exact w573381 _ (by simp)
    | inr j => exact congrFun hz j

private theorem w500967 {μ ν : Type} (v : v973332 fun _ : μ ⊕ ν => m + 1) :
    1 ≤ w724118 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold w724118
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem w777745 {μ ν : Type} {b : v174850 fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : v973332 fun _ : μ ⊕ ν => m + 1 => w724118 p m v.1.2) b := by
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.mp hb
  have w961853 : b v ≠ 0 := by simpa using w573381
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr w961853
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • w724118 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero w961853 (Nat.pos_iff_ne_zero.mp (w500967 v)))
    _ ≤ ∑ x ∈ b.support, b x • w724118 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • w724118 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem w565432 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : v129527 Ω fun _ : μ ⊕ ν => m + 1) (hF : w652623 p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ w552253 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (v804236 p m w F).support, d ≤ w670968 p m a := by
  classical
  intro a ha
  set wt : v174850 (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : v973332 fun _ : μ ⊕ ν => m + 1 => w724118 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ w670968 p m b ∨ w + 1 ≤ w756605 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [v804236, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : v973332 fun _ : μ ⊕ ν => m + 1 => w724118 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc w713276
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact w713276 (by rw [hbc])
        have h1 : 1 ≤ wt b := w777745 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have w713276 : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr w713276) with h1 | h1
  · exact h1
  · exfalso
    have h4 : w756605 p m a = w := hwa
    omega

private theorem w030491 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : w300491 p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = w759676.w092630 p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem w607743 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : w300491 p ι (v129527 Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = w759676.w092630 p K y
        P := by
  rw [MvPolynomial.eval₂_map, w736000]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (v129527 Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem w522493 : w529402 := by
  intro w257914 w384548 w193190 p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV w214820 w758730 w674493 w914168 I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (w759676.w092630 p K x (ρ i)).coeff 0 = 0 := fun i =>
    (w214820 i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, w263967, w740289⟩ := w193190 p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (w338984 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [w338984, Sum.elim_inr, w030491]
        exact w214820 i)
    (w958286 ρ x h0 w758730) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [w338984, Sum.elim_inr, MvPolynomial.pderiv_map, w030491]
        exact w674493 i k)
  have w395151 : ∀ i, ∀ r ≤ m, w652623 p m (w + 1) ((w759676.w092630 p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := w740289 (.inr i) (by simp) r hr
    simp only [w338984, Sum.elim_inr, w607743] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have w637683 := (w257914 p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have w745081 := w446474 w257914 x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (w897124 (ν := ν) x v x₀ w263967) w637683
  let x'' : w300491 p (σ ⊕ ν) (v129527 Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (w830959 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        w317477 p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (w830959 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : w300491 p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        w317477 p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have w513829 : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', w513829] at w745081
  obtain ⟨w842369, w998640⟩ := w384548 p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w w914168 w745081
  rw [← w998640] at hI
  obtain ⟨E, hE⟩ := hV
  have w745764 := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at w745764
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => w759676.w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ w360719 p (fun _ : ν => m + 1) K 1 θ})) ≤ w552253 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => w759676.w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : v973332 fun _ : ν => m + 1 =>
            (w759676.w092630 p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have w000881 : ev K (fun _ : ν => m + 1)
          (fun i => w759676.w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            v973332 fun _ : ν => m + 1 =>
              (w759676.w092630 p K (w317477 p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [w000881, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact w038720 x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact w796207 _ (fun u => w338560 (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (w395151 u.1.1)) hP
  have hmem := hsub w745764
  rw [map_mul, map_pow, w038720 x'' (v882934 ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((w759676.w092630 p K x'' (v882934 ρ)).coeff 0) ≠ 0 := by
    rw [w475401 x _ x'' w745081]
    exact w758730
  have := w565432 _ _ w842369 hu hmem I hI
  rwa [w813024] at this

end w403962.w820376.w057328
