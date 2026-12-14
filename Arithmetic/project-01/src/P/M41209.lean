module
public import P.M93806
public import P.M40837
public import P.M75570
public import P.M23795
public import P.M45192
public import P.M81207
public import P.M70363
public import P.M90344
public import P.M16006

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g M : ℕ}

open MvPolynomial

private theorem w141817 (P : w466598 g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → w034115 g) (F' : κ → w034115 g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ w666587 g M ∧ w912376 d (F i))
    (hF' : ∀ j, F' j ∈ w666587 g M ∧ w912376 d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.v185394 ℤ, (∀ i, (W i).IsWeightedHomogeneous P.v668546 d) ∧
      (∀ i, aeval P.w763552 (W i) = c * algebraMap (w034115 g) (w951984 g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.v185394 ℤ, (∀ j, (D j).IsWeightedHomogeneous P.v668546 d') ∧
        ∀ j, aeval P.w763552 (D j) = c * algebraMap (w034115 g) (w951984 g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.w368163 (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.w368163 (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have w956047 : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (w956047 j)]

private theorem w101335 (P : w466598 g M) (n₂ : (w935068 g 2 → w935068 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → w908040 σ) (h₂ : w692956 M n₂ ≠ 0)
    (σ₀ : w935068 g 2 → w935068 g M) (w645331 : w908040 σ₀)
    (h₀ : (w890875 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.v185394 ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g)) ∧
      (∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
        aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n)) ∧
      (∀ k, aeval P.w763552 (ch k) ≠ 0) ∧
      (∀ σ, w908040 σ → (w890875 M σ).1 ≠ 0 → ∃ k,
        aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1) ∧
      ∃ k₁ k₂, aeval P.w763552 (ch k₁) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 ∧
        aeval P.w763552 (ch k₂) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) := by
  classical
  let w655975 : Option {σ : w935068 g 2 → w935068 g M //
      w908040 σ ∧ (w890875 M σ).1 ≠ 0} → (w935068 g 2 → w935068 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have w986807 : ∀ o σ, w655975 o σ ≠ 0 → w908040 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [w655975, hs] at h
  have hte : ∀ σ', w692956 M (w655975 (some σ')) = (w890875 M σ'.1).1 := by
    intro σ'
    simp [w655975, w692956]
  have hnz : ∀ o, w692956 M (w655975 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : w935068 g 2 → w935068 g M //
    w908040 σ ∧ (w890875 M σ).1 ≠ 0})
  refine ⟨_, fun k => w875034 (w655975 (e.symm k)), fun k => P.w403804 _,
    fun k => ⟨_, w986807 _, P.w803989 _⟩, fun k => ?_, fun σ hσ w732630 => ⟨e (some ⟨σ, hσ, w732630⟩), ?_⟩,
    e (some ⟨σ₀, w645331, h₀⟩), e none, ?_, ?_⟩
  · rw [P.w803989]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (w034115 g) (w951984 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.w803989, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.w803989, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.w803989]
    rfl

private theorem w504259 {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem w145568 {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem w822774 {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem w859108 {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem w962930 {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem w245433 {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := w729997.w804999 (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => w504259 _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem w563861 (P : w466598 g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    {Ψ : Type} (U : Ψ → P.v687809) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : w594081 g => algebraMap P.v687809 (Localization.Away (U l))
      (Ideal.Quotient.mk P.v714870 (X (Sum.inl (fr l i)))) :
        MvPolynomial (w594081 g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {w517287 : MvPolynomial P.v185394 ℤ} (w112793 : w517287 ∉ P.v714870)
    (ht : Ideal.Quotient.mk P.v714870 w517287 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))]
    (f : Frame g M) (hf : W f ∉ P.v714870) {w896646 : MvPolynomial P.v185394 ℤ} (w690464 : w896646 ∉ P.v714870)
    (hfu : (aeval fun i : w594081 g => algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w896646))
      (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f i)))) :
        MvPolynomial (w594081 g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.v714870 w896646)).toRingHom.Etale) :
    Nonempty (v160468.w114334 ℤ
      (fun s => algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
        (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f s)))))
      (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (Ideal.Quotient.mk P.v714870 (W f)))) := by
  classical
  have w596599 : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) := inferInstance
  let ι : P.v687809 →+* w951984 g := Ideal.Quotient.lift P.v714870 (aeval P.w763552).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.v714870 G) = aeval P.w763552 G := fun G => rfl
  have w337739 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have w713276 : ∀ G, G ∉ P.v714870 → aeval P.w763552 G ≠ 0 := fun G hG h => hG ((P.v583550 G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.v714870 w517287)) := (w713276 w517287 w112793).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.v714870 w517287) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g)
      (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.v714870 w517287)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [w337739 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : w594081 g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (w951984 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((w200425 a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
  have hd : ∀ a r, d a (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) r) =
      w200425 a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have w557112 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
        (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f' j)))))).det =
      algebraMap (w034115 g) (w951984 g) (w725268 M f') := by
    intro f'
    rw [show w725268 M f' = w637918 fun s => w252331 M (f' s) from rfl, ← w772568]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have w477261 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
        (algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
          (Ideal.Quotient.mk P.v714870 (X (Sum.inl a))))) = ⊤ := by
    have h := w729997.w460115 (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (Ideal.Quotient.mk P.v714870 w517287) U ht
      (fun l i => Ideal.Quotient.mk P.v714870 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have w356173 : algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287))
      (Ideal.Quotient.mk P.v714870 w896646) ≠ 0 := fun h => w713276 w896646 w690464 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (w034115 g) (w951984 g) (w725268 M f) ≠ 0 := fun h =>
    w713276 _ hf (by rw [hW, h, mul_zero])
  refine w439130.w056416.w201937 hinj _
    (fun f' => algebraMap P.v687809 (Localization.Away (Ideal.Quotient.mk P.v714870 w517287)) (Ideal.Quotient.mk P.v714870 (W f'))) d (c : w951984 g) (fun f' => ?_) w477261
    (fun ω hω => @w729997.w664481 ℤ _ (w951984 g) (w594081 g) _ _ _ _ _ _ _ _
      w596599 _ _ hinj _ _ w356173 (w245433 _ _ _ hfu) d
      (by have h := w557112 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, w557112]

private theorem w415001 (hM : 0 < M) :
    Polynomial.aeval (w794249 M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : w794249 M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [w794249, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem w466598.w296009 (w586463 : v276569.w441213) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : w399623 g M) (w592256 : w555918 g M) (w775088 : w703035 g M)
    (w062432 : w688208 g M) (P : w466598 g M)
    (σ₀ : w935068 g 2 → w935068 g M) (n₂ : (w935068 g 2 → w935068 g M) → ℤ)
    (w645331 : w908040 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → w908040 σ)
    (h₀ : (w890875 M σ₀).1 ≠ 0) (h₂ : w692956 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 →
      (x₂ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : w651927 g M, T.w882065 := by
  classical
  obtain ⟨c, hc, W, w380926, hW, D, w706330, hD⟩ := w141817 P (fun f : Frame g M => w725268 M f)
    (fun E : Fin g → w935068 g M => w829896 M E) (w277345 g) (g + 2)
    (fun f => ⟨w616626 M f, w656840 M f⟩)
    (fun E => ⟨w740119 M E, w808388 M E⟩)
  obtain ⟨r, ch, w967557, hch, w490638, w288976, k₁, k₂, hk₁, hk₂⟩ := w101335 P n₂ hn₂ h₂ σ₀ w645331 h₀
  obtain ⟨a, m, w667821, eqn, Δ, ha, w572590, w594103, w346771, w477261, w003287, w062088, het⟩ :=
    P.w465219 hfin w592256 w062432 hc W w380926 hW D w706330 hD ch w967557 hch
  obtain ⟨N₁, hN₁, w216252⟩ := P.w711683 w062432 hc W hW D hD ch hch
  have w713276 : ∀ G, G ∉ P.v714870 ↔ aeval P.w763552 G ≠ 0 := fun G => (P.v583550 G).not
  have w950038 : Function.Injective (algebraMap (w034115 g) (w951984 g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.v714870 := (w713276 _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ w950038).2 h₀)
  have w350679 : ∀ f : MvPolynomial P.v185394 ℤ, ch k₂ * f ∈ P.v714870 ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.v714870 ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.w763552 a' = 0 := (P.v583550 a').1 ha'
    let x₁ : P.ring := ⟨aeval P.w763552 (ch k₁), P.w007966 _⟩
    let x₂ : P.ring := ⟨aeval P.w763552 (ch k₂), P.w007966 _⟩
    let y : P.ring := ⟨aeval P.w763552 f, P.w007966 _⟩
    let z : P.ring := ⟨aeval P.w763552 q, P.w007966 _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.w763552 (ch k₂) * aeval P.w763552 f = aeval P.w763552 q * aeval P.w763552 (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.w010766 w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.v583550 _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : w951984 g) * aeval P.w763552 (ch k₁) = aeval P.w763552 f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, w945698, w423081⟩ := P.w841226 w586463 w775088
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.v714870))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, w967557 k₁, w967557 k₂⟩
  obtain ⟨value, w012739⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, w137641 τ →
      ∀ (G : MvPolynomial P.v185394 ℤ) (F : w034115 g), aeval P.w763552 G = algebraMap (w034115 g) (w951984 g) F →
        ∀ x : w144373 g, x.1 none = 1 → w144437 x.1 = τ →
          aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : w137641 τ then (P.v950857 h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.v950857 hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have w681601 : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) w945698
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have w463522 : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have w628794 : Nf ∣ N₀ := dvd_mul_left _ _
  have w350527 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.v714870 (W f))).radical := fun N hN k =>
    w822774 _ _ (w145568 (w463522 N hN) (w216252 k).1)
  have w218517 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.v714870 (D E))).radical := fun N hN k =>
    w822774 _ _ (w145568 (w463522 N hN) (w216252 k).2)
  have w114889 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → w935068 g M) =>
        Ideal.Quotient.mk P.v714870 (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.v714870 (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have w155199 : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [w155199, map_mul (Ideal.Quotient.mk P.v714870) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.v714870 (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.v714870 (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.v714870 (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.v714870 (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, w350527 N hN k⟩, w218517 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨w037897, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k))) :=
    fun N hN k => w729997.w289776 _ _ (w114889 N hN k) fun p =>
      w729997.w657367 _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ∈ P.v714870 := by
    intro y
    obtain ⟨q, hq, w190203⟩ := P.integral y
    refine ⟨q, hq, (P.v583550 _).2 ?_⟩
    have hφ : (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M) :=
      MvPolynomial.ringHom_ext (fun n => w504259 _ _ n)
        (fun a => by simp [w466598.w763552])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans w190203
  refine ⟨{
      cone :=
        { θ := w935068 g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.v714870,
          w582376 := fun G hG n => P.w216790 hG n, integral := hint,
          k₁ := w277345 g, W := W, w945878 := w380926,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((w667821 α).2.1 i) : P.v185394))ᶜ,
          eqn := eqn, w399424 := w572590, Δ := Δ, w720922 := w594103, w245440 := w346771, span := w477261 }
      w693887 := Equiv.refl _, w322887 := Equiv.refl _, value := value, c := c, w444814 := hc, k₁_eq := rfl,
      w207695 := ?_, ρ := (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g).toRingHom,
      w442869 := rfl, w527834 := fun a => aeval_X _ _, w426594 := hW, D := D, w723425 := w706330, w091052 := hD,
      root := X (Sum.inr P.root), w950674 := ?_, w898745 := (aeval_X _ _).trans P.w139191,
      r := r, ch := ch, w598866 := w967557, w042816 := ?_,
      w825449 := fun k => (w713276 _).2 (w490638 k),
      w442412 := fun F hF => P.w298428 hF, w841136 := ?_,
      w828218 := fun G d hG => P.w442569 hG,
      N₀ := N₀, w578742 := w681601, smooth := hsmooth,
      w191880 := fun N hN k => w859108 _ (w350527 N hN k),
      w748187 := fun N hN k => w859108 _ (w218517 N hN k), w802952 := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, w497726 := Polynomial.cyclotomic.monic _ _,
      w892132 := ?_, w054517 := fun p hp w237598 => (w423081 p hp fun h => w237598 (h.trans w628794)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, w860637 := ?_, w301045 := ?_ },
    ⟨rfl, fun σ hσ w732630 => w288976 σ hσ fun h => w732630 (Subtype.ext h), w350679⟩⟩
  · intro τ hτ
    obtain ⟨x₀, w705225, w662807⟩ := w959643 hτ 1
    have w573381 : ∀ (G : MvPolynomial P.v185394 ℤ) (F : w034115 g),
        aeval P.w763552 G = algebraMap (w034115 g) (w951984 g) F →
        aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = w439130.w056416.w999892.v080867 x₀ F :=
      fun G F h => w012739 τ hτ G F h x₀ w662807 w705225
    have w513829 : ∀ f, w439130.w056416.w999892.v080867 x₀ (w725268 M f) = w593078 M τ f := fun f => by
      change (w725268 M f).1 x₀ = _
      rw [w629404, w662807, w705225, one_pow, one_mul]
    have hT : ∀ σ, w439130.w056416.w999892.v080867 x₀ (w890875 M σ).1 = w941579 M τ σ := by
      intro σ
      rw [w890875, SubmonoidClass.coe_finsetProd, map_prod, w941579]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (w252331 M (σ s)).1 x₀ = _
      rw [w025360, w662807, w705225, one_mul]
    have w133151 : ∀ f, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (W f) =
        c * w593078 M τ f := fun f => by
      rw [w573381 (W f) ((c : w034115 g) * w725268 M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, w513829]
    have w675665 : ∀ E, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (D E) =
        c * w439130.w056416.w999892.v080867 x₀ (w829896 M E) := fun E => by
      rw [w573381 (D E) ((c : w034115 g) * w829896 M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.v714870, aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = 0 := fun G hG =>
      (w573381 G 0 (by rw [map_zero]; exact (P.v583550 G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := w062432.2 τ hτ
    let φ : w666587 g M →+* ℂ :=
      (w439130.w056416.w999892.v080867 x₀).toRingHom.comp (w666587 g M).val.toRingHom
    have w483415 : φ (w890875 M σ) ≠ 0 := by
      change w439130.w056416.w999892.v080867 x₀ (w890875 M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := w962930 φ _ (w062432.1 σ hσ).1 w483415
    obtain ⟨E, hE⟩ := w962930 φ _ (w062432.1 σ hσ).2 w483415
    change w439130.w056416.w999892.v080867 x₀ (w725268 M f) ≠ 0 at hf
    change w439130.w056416.w999892.v080867 x₀ (w829896 M E) ≠ 0 at hE
    rw [w513829] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.v714870, aeval (Sum.elim (w667951 M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (w667951 M τ) fun y => value y τ) (W f) = c * w593078 M τ f
    refine ⟨hI, ?_, ⟨f, by rw [w133151]; exact mul_ne_zero hc' hf⟩, w133151⟩
    obtain ⟨w875864, w293437⟩ := w288976 σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra w264725
    push Not at w264725
    let ψ : MvPolynomial P.v185394 ℤ →+* ℂ :=
      (aeval (Sum.elim (w667951 M τ) fun y => value y τ) : MvPolynomial P.v185394 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.v714870 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact w264725 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (w062088 w875864 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (w667951 M τ) fun y => value y τ) (C a * (ch w875864 * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, w573381 _ _ w293437, hT, w675665, w133151] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.w847378]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.v185394)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [w692956, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.w299009 G
    obtain ⟨m', hm'⟩ := w805270 hfin w592256 w062432 hn hx hxi
    obtain ⟨F, hF, w826622⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.w763552 G * aeval P.w763552 (ch k) ^ m' = _
    rw [e, ← w826622]
    rfl
  · intro N hN k f hf
    change W f ∉ P.v714870 at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.v714870
    · have h0 : (0 : P.v687809) ∈ Submonoid.powers (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have w799918 : aeval P.w763552 (ch k) ≠ 0 := fun h =>
        ht ((P.v583550 _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.v714870 := by
        by_contra w264725
        push Not at w264725
        obtain ⟨n, hn⟩ := w218517 N hN k
        have w882262 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.v714870 (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (w264725 E))
        rw [w882262, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.v583550, map_pow] at hn
        exact ht ((P.v583550 _).2 (pow_eq_zero_iff'.1 hn).1)
      have w690464 : C a * (ch k * D E * W f) ∉ P.v714870 := by
        rw [w713276, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero w799918 ((w713276 _).1 hE)) ((w713276 _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (w951984 g) := charZero_of_injective_algebraMap (algebraMap ℚ (w951984 g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact w563861 P W hW
        (fun p : Frame g M × (Fin g → w935068 g M) => Ideal.Quotient.mk P.v714870 (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (w114889 N hN k) f hf w690464 (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.v185394 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.v714870
    rw [P.v583550, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.w139191, Polynomial.aeval_algebraMap_apply, w415001 hM, map_zero]
  · intro p hp w237598 w219224 _ _ ω hω
    obtain ⟨hprime, hnot, w488086⟩ := (w423081 p hp fun h => w237598 (h.trans w628794)).2 w219224 ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, w488086⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(w667821 α).1, (w667821 α).2.1, (w667821 α).2.2, (w003287 α).1, (w003287 α).2.1,
      (dvd_mul_left _ _).trans (w003287 α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (w062088 k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem w466598.w832534 (w586463 : v276569.w441213) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : w399623 g M) (w592256 : w555918 g M) (w775088 : w703035 g M)
    (w062432 : w688208 g M) (P : w466598 g M)
    (σ₀ : w935068 g 2 → w935068 g M) (n₂ : (w935068 g 2 → w935068 g M) → ℤ)
    (w645331 : w908040 σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → w908040 σ)
    (h₀ : (w890875 M σ₀).1 ≠ 0) (h₂ : w692956 M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 →
      (x₂ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (w651927 g M) :=
  let ⟨T, _⟩ := P.w296009 w586463 hM h4 hfin w592256 w775088 w062432 σ₀ n₂ w645331 hn₂ h₀ h₂ hreg
  ⟨T⟩

end w439130.w611278
