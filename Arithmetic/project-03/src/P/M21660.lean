module
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Cardinal

private lemma w152957 (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have hinj : Function.Injective (Module.finBasis ℚ L).equivFun :=
    (Module.finBasis ℚ L).equivFun.injective
  have : Countable L := hinj.countable
  exact Cardinal.mk_le_aleph0

private lemma w262745 {L K₁ K₂ : Type} [Field L] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (hL : #L ≤ ℵ₀) (hK : ℵ₀ < #K₁) (w231441 : #K₁ = #K₂)
    (f : L →+* K₁) (g : L →+* K₂) : ∃ φ : K₁ ≃+* K₂, ∀ x, φ (f x) = g x := by
  let : Algebra L K₁ := f.toAlgebra
  let : Algebra L K₂ := g.toAlgebra
  have : FaithfulSMul L K₁ := (faithfulSMul_iff_algebraMap_injective L K₁).mpr f.injective
  have : FaithfulSMul L K₂ := (faithfulSMul_iff_algebraMap_injective L K₂).mpr g.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis L K₁
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis L K₂
  have c₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₁ hL hK
  have c₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₂ hL
    (w231441 ▸ hK)
  obtain ⟨e⟩ : Nonempty (t₁ ≃ t₂) := Cardinal.eq.mp (c₁.symm.trans (w231441.trans c₂))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₂
  let E : Algebra.adjoin L (Set.range ((↑) : t₁ → K₁)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : t₂ → K₂)) :=
    (ht₁.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv L e)).trans ht₂.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ E.toRingEquiv, fun x => ?_⟩
  have h₁ : f x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₁ → K₁))) K₁
      (algebraMap L _ x) := rfl
  have h₂ : g x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₂ → K₂))) K₂
      (algebraMap L _ x) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, h₂]
  simp

private lemma w681237 (L : Type) [Field L] [NumberField L]
    (i s : L →+* ℂ) : ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (i x) = s x :=
  w262745 (w152957 L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl i s


private lemma w903292 {ι : Type} (φ : ℂ ≃+* ℂ) (J : Ideal (MvPolynomial ι ℂ))
    {k : ℕ} (h : ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J, ¬ AlgebraicIndependent ℂ v) :
    ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J.map (MvPolynomial.map (φ : ℂ →+* ℂ)),
      ¬ AlgebraicIndependent ℂ v := by
  intro v w573381
  have hcoe : ((MvPolynomial.mapEquiv ι φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ) :
      MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.map (φ : ℂ →+* ℂ) :=
    RingHom.ext fun _ => rfl
  let Ψ := Ideal.quotientEquiv J (J.map (MvPolynomial.map (φ : ℂ →+* ℂ)))
    (MvPolynomial.mapEquiv ι φ) (by rw [hcoe])
  have hΨ : ∀ p, Ψ (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (φ : ℂ →+* ℂ) p) := fun p => by
    simp only [Ψ, Ideal.quotientEquiv_mk]
    rfl
  have key : ∀ p : MvPolynomial (Fin k) ℂ,
      Ψ (aeval (fun n => Ψ.symm (v n)) p) = aeval v (MvPolynomial.map (φ : ℂ →+* ℂ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, map_C, aeval_C]
      show Ψ (Ideal.Quotient.mk J (C a)) = Ideal.Quotient.mk _ (C (φ a))
      rw [hΨ, map_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, RingEquiv.apply_symm_apply]
  refine h (fun n => Ψ.symm (v n)) ?_
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 := key p
  rw [hp, map_zero] at h1
  have h2 := (algebraicIndependent_iff.mp w573381) _ h1.symm
  exact MvPolynomial.map_injective _ φ.injective (by rw [h2, map_zero])

variable {g M : ℕ}

private lemma w086262 {L ι : Type} [Field L] (s : L →+* ℂ)
    (f : ι → (Fin g → ℂ) → ℂ) (p : MvPolynomial ι L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) f p z = eval₂ s (fun c => f c z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p n hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma w537326 {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (p : MvPolynomial (w935068 g M) L) :
    p ∈ w669031 L s τ' M σ ε ↔ ∀ z, w029429 s τ' σ ε p z = 0 := by
  rw [w669031, RingHom.mem_ker, funext_iff]
  simp only [w086262, w029429, Pi.zero_apply]

private lemma w271728 (hA : w944295) {L : Type} [Field L]
    (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : w137641 τ')
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (p : MvPolynomial (w935068 g M) L) :
    AnalyticOnNhd ℂ (w029429 s τ' σ ε p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert (analyticOnNhd_const (v := s a) : AnalyticOnNhd ℂ (fun _ : Fin g → ℂ => s a) _)
      using 1
    funext z
    simp [w029429]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [w029429]
  | mul_X p n hp =>
    convert hp.mul ((analyticOnNhd_const (v := ε n)).mul (hA g M τ' hτ' (σ n))) using 1
    funext z
    simp [w029429]

private lemma w118547 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (A B : MvPolynomial (w935068 g M) L) :
    ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ A / ρ B = ρ PQ.1 / ρ PQ.2 := by
  by_cases hB : ρ B = 0
  · exact ⟨(0, 1), by simp, by simp [hB]⟩
  · exact ⟨(A, B), hB, rfl⟩

private lemma v153612 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (k : F)
    (hk : k ∈ w508860 hM ρ) :
    ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := by
  unfold w508860 at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact w118547 ρ _ _
  | algebraMap x =>
    refine ⟨(C x, 1), by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ρ.commutes]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * Q' + P' * Q, Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hQ hQ']
    ring
  | inv x hx ih =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ih
    rw [inv_div]
    exact w118547 ρ _ _
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]

private def w286987 {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K)
    (f : MvPolynomial ι E) : MvPolynomial ι K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π π.map_zero (AddMonoidAlgebra.coeff f))

private lemma w785956 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (w286987 π f).coeff m = π (f.coeff m) :=
  Finsupp.mapRange_apply (hf := π.map_zero) ..

private def w617333 {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K) :
    MvPolynomial ι E →+ MvPolynomial ι K where
  toFun := w286987 π
  map_zero' := by ext m; simp [w785956]
  map_add' f f' := by ext m; simp [w785956]

private lemma w481263 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (w617333 π f).coeff m = π (f.coeff m) :=
  w785956 π f m

private lemma w593641 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (n : ι) :
    w617333 π (f * X n) = w617333 π f * X n := by
  classical
  ext m
  rw [w481263, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [w481263]

private lemma w803746 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (p : MvPolynomial ι K) :
    w617333 π (f * MvPolynomial.map (algebraMap K E) p) = w617333 π f * p := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, mul_comm f, mul_comm _ (C a)]
    ext m
    rw [w481263, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      w481263, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [(MvPolynomial.map (algebraMap K E)).map_add, mul_add, (w617333 π).map_add, hp, hq,
      mul_add]
  | mul_X p n hp =>
    rw [show f * MvPolynomial.map (algebraMap K E) (p * X n) =
      (f * X n) * MvPolynomial.map (algebraMap K E) p by simp; ring, hp, w593641]
    ring

private lemma w010944 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (a : E) (p : MvPolynomial ι K) :
    w617333 π (C a * MvPolynomial.map (algebraMap K E) p) = C (π a) * p := by
  classical
  rw [w803746]
  congr 1
  ext m
  rw [w481263, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma w129988 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (P : Ideal (MvPolynomial ι K)) {G : MvPolynomial ι E}
    (hG : G ∈ P.map (MvPolynomial.map (algebraMap K E))) : w617333 π G ∈ P := by
  have key : ∀ f, w617333 π (f * G) ∈ P := by
    have hG' : G ∈ Ideal.span (MvPolynomial.map (algebraMap K E) '' (P : Set _)) := hG
    clear hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro f
      rw [w803746]
      exact P.mul_mem_left _ hp
    | zero => intro f; simp
    | add x y _ _ hx hy =>
      intro f
      rw [mul_add, map_add]
      exact P.add_mem (hx f) (hy f)
    | smul a x _ hx =>
      intro f
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

private lemma w436082 (w371800 : w036464)
    (w582830 : w821816) (w951729 : w863792) (w214820 : w738471)
    {g M : ℕ} (hg : 1 ≤ g) (hM2 : 2 ≤ M) (w751895 : 2 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) {L : Type} [Field L] [NumberField L] (i : L →+* ℂ)
    (w099240 : w211016 L i τ M) (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : w137641 τ') (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (w246785 : w669031 L s τ' M σ ε = w798904 L i τ M) :
    Ideal.map (MvPolynomial.map s) (w798904 L i τ M) =
      w669031 ℂ (RingHom.id ℂ) τ' M σ ε := by
  have w528673 : w798904 ℂ (RingHom.id ℂ) τ M =
      w669031 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) 1 := by
    simp [w798904, w669031]
  have w726948 : Ideal.map (MvPolynomial.map i) (w798904 L i τ M) =
      w798904 ℂ (RingHom.id ℂ) τ M := w099240
  have hε0 : ∀ c, ε c ≠ 0 := fun c h => by simpa [h] using hε c
  have hPi : (Ideal.map (MvPolynomial.map i) (w798904 L i τ M)).IsPrime := by
    rw [w726948, w528673]
    exact w371800 g M τ _ _ hτ
  have hPs := w951729 L _ (w798904 L i τ M) i s hPi
  have hle : Ideal.map (MvPolynomial.map s) (w798904 L i τ M) ≤
      w669031 ℂ (RingHom.id ℂ) τ' M σ ε := by
    rw [Ideal.map_le_iff_le_comap, ← w246785]
    intro p hp
    rw [Ideal.mem_comap, w537326]
    rw [w537326] at hp
    intro z
    simpa [w029429, eval₂_map] using hp z
  obtain ⟨φ, hφ⟩ := w681237 L i s
  have hcomp : (MvPolynomial.map (φ : ℂ →+* ℂ)).comp (MvPolynomial.map i) =
      (MvPolynomial.map s : MvPolynomial (w935068 g M) L →+*
        MvPolynomial (w935068 g M) ℂ) := by
    have w096076 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, w096076]
  have w963968 : Ideal.map (MvPolynomial.map s) (w798904 L i τ M) =
      (Ideal.map (MvPolynomial.map i) (w798904 L i τ M)).map
        (MvPolynomial.map (φ : ℂ →+* ℂ)) := by
    rw [Ideal.map_map, hcomp]
  have w194282 : ∀ v : Fin (g + 1 + 1) → MvPolynomial (w935068 g M) ℂ ⧸
      Ideal.map (MvPolynomial.map s) (w798904 L i τ M), ¬ AlgebraicIndependent ℂ v := by
    rw [w963968]
    apply w903292
    rw [w726948, w528673]
    exact (w582830 g M τ _ _ hg hM2 w751895 hτ fun _ => one_ne_zero).2
  exact w214820 _ _ _ (g + 1) hPs (w371800 g M τ' σ ε hτ') hle
    (w582830 g M τ' σ ε hg hM2 w751895 hτ' hε0).1 w194282

theorem w915033 : w780430 := by
  intro hAn w025539 w371800 w582830 w951729 w214820 g M hM hg hM2 w751895 τ hτ L _ _ i y _ w099240 F _ _ ρ hcone
    s τ' σ ε hτ' hε w441061 n r c hc hae
  classical
  have w563671 : RingHom.ker ρ = w798904 L i τ M := hcone
  have w246785 : w669031 L s τ' M σ ε = w798904 L i τ M := w441061.symm.trans w563671
  have w550629 := w436082 w371800 w582830 w951729 w214820 hg hM2 w751895 hτ i w099240 s hτ' σ ε hε w246785
  have hrep : ∀ j, ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r j : w508860 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 :=
    fun j => v153612 hM ρ _ (r j).2
  obtain ⟨PQ, hPQ, w903394, w688553⟩ : ∃ PQ : Fin n → MvPolynomial (w935068 g M) L ×
      MvPolynomial (w935068 g M) L, (∀ j, ρ (PQ j).2 ≠ 0) ∧
      (∀ j, ((r j : w508860 hM ρ) : F) = ρ (PQ j).1 / ρ (PQ j).2) ∧
      ∀ j z, w692027 s τ' σ ε ρ ((r j : w508860 hM ρ) : F) z =
        w029429 s τ' σ ε (PQ j).1 z / w029429 s τ' σ ε (PQ j).2 z :=
    ⟨fun j => (hrep j).choose, fun j => (hrep j).choose_spec.1, fun j => (hrep j).choose_spec.2,
      fun j z => by rw [w692027, dif_pos (hrep j)]⟩
  have w317102 : ∀ p q z, w029429 s τ' σ ε (p * q) z =
      w029429 s τ' σ ε p z * w029429 s τ' σ ε q z := fun p q z => by
    simp [w029429]
  have w115677 : ∀ (S : Finset (Fin n)) (f : Fin n → MvPolynomial (w935068 g M) L) z,
      w029429 s τ' σ ε (∏ j ∈ S, f j) z = ∏ j ∈ S, w029429 s τ' σ ε (f j) z :=
    fun S f z => map_prod (eval₂Hom s fun c => ε c * w304546 M τ' z (σ c)) f S
  obtain ⟨Q, w880091⟩ : ∃ Q, Q = ∏ j, (PQ j).2 := ⟨_, rfl⟩
  obtain ⟨A, w948971⟩ : ∃ A : Fin n → MvPolynomial (w935068 g M) L,
      A = fun j => (PQ j).1 * ∏ k ∈ Finset.univ.erase j, (PQ k).2 := ⟨_, rfl⟩
  have w413192 : ρ Q ≠ 0 := by
    rw [w880091, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hPQ j
  have w869645 : Q ∉ w669031 L s τ' M σ ε := by
    rw [← w441061, RingHom.mem_ker]
    exact w413192
  have hQz : ∃ z, w029429 s τ' σ ε Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact w869645 ((w537326 s τ' σ ε Q).mpr hcon)
  have w671893 : ∀ᵐ z, w029429 s τ' σ ε Q z ≠ 0 := by
    have h0 := w025539 g _ (w271728 hAn s hτ' σ ε Q) hQz
    rw [ae_iff]
    simpa using h0
  obtain ⟨G, w281082⟩ : ∃ G : MvPolynomial (w935068 g M) ℂ,
      G = ∑ j, C (c j) * MvPolynomial.map s (A j) := ⟨_, rfl⟩
  have hG : ∀ z, w029429 (RingHom.id ℂ) τ' σ ε G z =
      ∑ j, c j * w029429 s τ' σ ε (A j) z := by
    intro z
    simp [w281082, w029429, eval₂_map]
  have w073696 : ∀ᵐ z, w029429 (RingHom.id ℂ) τ' σ ε G z = 0 := by
    filter_upwards [w671893, hae] with z w922698 hz2
    have w871645 : ∀ j, w029429 s τ' σ ε (PQ j).2 z ≠ 0 := by
      intro j hj
      apply w922698
      rw [w880091, w115677]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have w220495 : ∀ j, c j * w029429 s τ' σ ε (A j) z =
        w029429 s τ' σ ε Q z *
          (c j * w692027 s τ' σ ε ρ ((r j : w508860 hM ρ) : F) z) := by
      intro j
      simp only [w688553, w948971, w880091, w317102, w115677]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => w029429 s τ' σ ε (PQ k).2 z)
        (Finset.mem_univ j)]
      field_simp [w871645 j]
    rw [hG, Finset.sum_congr rfl fun j _ => w220495 j, ← Finset.mul_sum, hz2, mul_zero]
  have w811078 : ∀ z, w029429 (RingHom.id ℂ) τ' σ ε G z = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := w025539 g _ (w271728 hAn (RingHom.id ℂ) hτ' σ ε G) hcon
    have hN : ∀ᵐ z, w029429 (RingHom.id ℂ) τ' σ ε G z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    obtain ⟨z, w922698, hz2⟩ := (w073696.and hN).exists
    exact hz2 w922698
  have w232560 : G ∈ Ideal.map (MvPolynomial.map s) (w798904 L i τ M) := by
    rw [w550629]
    exact (w537326 _ τ' σ ε G).mpr w811078
  obtain ⟨j₀, w095346⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  let : Algebra L ℂ := s.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : ℂ →ₗ[L] L, π (c j₀) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace L ℂ
    have hb : b.repr (c j₀) ≠ 0 := (LinearEquiv.map_ne_zero_iff b.repr).mpr w095346
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hb
    exact ⟨b.coord k, by simpa using hk⟩
  have w424751 := w129988 π (w798904 L i τ M) (G := G) w232560
  have w980015 : w617333 π G = ∑ j, C (π (c j)) * A j := by
    rw [w281082, map_sum]
    exact Finset.sum_congr rfl fun j _ => w010944 π (c j) (A j)
  rw [w980015, ← w563671, RingHom.mem_ker, map_sum] at w424751
  have w128235 : ∀ j, ρ (A j) = ((r j : w508860 hM ρ) : F) * ρ Q := by
    intro j
    simp only [w948971, w880091, map_mul, map_prod]
    rw [w903394 j, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (PQ k).2) (Finset.mem_univ j)]
    field_simp [hPQ j]
  have hF : ∑ j, algebraMap L F (π (c j)) * ((r j : w508860 hM ρ) : F) = 0 := by
    have h1 : ρ Q * ∑ j, algebraMap L F (π (c j)) * ((r j : w508860 hM ρ) : F) = 0 := by
      rw [Finset.mul_sum, ← w424751]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, w128235, ← MvPolynomial.algebraMap_eq, ρ.commutes]
      ring
    exact (mul_eq_zero.mp h1).resolve_left w413192
  refine ⟨fun j => algebraMap L (w508860 hM ρ) (π (c j)),
    fun j => isAlgebraic_algebraMap _, ?_, ?_⟩
  · intro h
    exact hπ ((map_eq_zero_iff _ (algebraMap L (w508860 hM ρ)).injective).mp
      (congrFun h j₀))
  · apply Subtype.ext
    simpa using hF

end w439130.w611278
