import P.M67895
import P.M32013

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

section w090445
variable {R : Type} [CommRing R] {r : ℕ}

private lemma w692298 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma w832893 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : w923389 2 A B := by
  intro μ hμ
  rcases w692298 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma w923389.v925346 {A B : MvPolynomial (Fin r) R} (h : w923389 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma w923389.v800114 {A B : MvPolynomial (Fin r) R} (h : w923389 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma v999184 (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end w090445

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma w355892 (P : MvPolynomial (Fin r) ℤ) :
    (w576920 s P).coeff 0 = aeval s P := by
  change constantCoeff (w576920 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [w576920]
  | add p q hp hq => simp only [w576920, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [w576920, map_mul, aeval_X] at *; rw [hp]; simp

private lemma w470703 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (w576920 s P) = w576920 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [w576920]
  | add p q hp hq => simp only [w576920, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [w576920, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma w560257 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (w576920 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (w576920 s P) 0
  rw [w470703, w355892] at h
  simpa using h.symm

private lemma w212702 (hs : Function.Surjective (v080867 s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [v080867, w733528]

private def w466165 (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma w221277 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    w466165 s P j = aeval s (pderiv j P) := rfl

private lemma w111202 (P Q : MvPolynomial (Fin r) ℤ) : w466165 s (P + Q) = w466165 s P + w466165 s Q := by
  ext j; simp [w466165]

private lemma w477036 (P Q : MvPolynomial (Fin r) ℤ) : w466165 s (P - Q) = w466165 s P - w466165 s Q := by
  ext j; simp [w466165]

private lemma w838503 (P Q : MvPolynomial (Fin r) ℤ) :
    w466165 s (P * Q) = aeval s P • w466165 s Q + aeval s Q • w466165 s P := by
  ext j; simp [w466165, Derivation.leibniz]

private lemma w665492 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    w466165 s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • w466165 s P := by
  ext j; simp [w466165]; ring

private lemma w693251 (i : Fin r) : w466165 s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [w466165, pderiv_X]
  · simp [w466165, pderiv_X, h, Ne.symm h]

private lemma w675562 (i : Fin r) (v : ℤ) : w466165 s (X i - C v) = Pi.single i 1 := by
  rw [w477036, ← w693251 s i]
  ext j; simp [w466165]

private def w643439 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ w466165 s P = g}

private lemma w274724
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ w643439 s) : ∃ P, aeval s P = 0 ∧ w466165 s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [w466165]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], w111202 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [w838503, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma w900711 {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma w393361 {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [w900711 x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma w853063 {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (w513829 : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl w513829) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma w263304 {P : Ideal (𝓞 F)} [w022361 : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (w948415 : θ ∈ P) (w258792 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP w022361.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, w812489⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at w812489
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 w948415) (Ideal.pow_le_self two_ne_zero)
    rw [w812489, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact w022361.ne_top hle
  · rw [w812489, pow_one]
  · rw [w812489] at hmem
    exact absurd hmem w258792

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma w432901
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [w022361 : P.IsMaximal] (hP : P ≠ ⊥) (w948415 : θ ∈ P)
    (w258792 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ w643439 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ w643439 s) ⊔ P • ⊤ with hK'
  have w239453 : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → w466165 s Q' ∈ K' → w466165 s Q ∈ K' := by
    intro Q Q' h h'
    have hd : w466165 s Q - w466165 s Q' ∈ K' := by
      rw [← w477036]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → w466165 s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → w466165 s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [w838503]
      exact K'.add_mem (w239453 _ ha _) (w239453 _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [w111202]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have w212091 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → w466165 s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (w263304 hP w948415 w258792 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, w212091]) ?_
    rw [w111202, w838503, w675562, w212091]
    refine K'.add_mem (K'.add_mem ?_ (w239453 _ w948415 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have w462571 : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have w264725 : ∀ Q, w466165 s Q ∈ K' := by
    intro Q
    have hsplit : w466165 s Q =
        w466165 s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + w466165 s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [w477036, sub_add_cancel]
    rw [hsplit, w665492]
    exact K'.add_mem (hP1 _ (w462571 (aeval s Q)) _ (by simp)) (w239453 _ (P.mul_mem_right _ hq) _)
  exact w393361 fun i => w693251 s i ▸ w264725 (X i)

private lemma w097967
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (w522544 : δ ≠ 0)
    (w801081 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ w643439 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ w643439 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ w643439 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact w522544 (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have w697374 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := w801081 p inferInstance w697374
      exact w853063 (w432901 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have w790760 : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [w900711 x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl w790760)

private lemma w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma w121753 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma w424046 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ w640820 F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have w477261 : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff w477261]
  have w713276 : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => w477261 (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (w713276 P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (w713276 P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := w021529 F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P w022361 w481518 => ?_⟩
  · have hμ : 0 ≤ w640820 F := by unfold w640820; positivity
    have h := w121753 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (w881864 w _) hμ)
    simpa [house_pow] using h
  · have w572634 : P ∈ S := (hmem P).2 ⟨w022361.isPrime, (Ideal.span_singleton_le_iff_mem _).2 w481518⟩
    have h1 : y - x ⟨P, w572634⟩ ∈ P ^ 2 := hy P w572634
    have w469865 : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow w481518 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, w572634⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 w469865
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, w572634⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, w572634⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem w584972 : w505814 := by
  intro F _ _ δ hδ
  obtain ⟨θ, w196146, hθ⟩ := w424046 δ hδ
  refine ⟨θ, w196146, fun r s i₁ v hs hsurj w560890 i => ?_⟩
  have w765068 := w212702 s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ w643439 s := by
    intro i
    obtain ⟨P, hP⟩ := w560890 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.v925346
      rw [w355892] at h
      simpa using h
    · ext j
      have h := hP.v800114 j
      rw [w560257] at h
      rw [w221277, h, coeff_C_mul, v999184]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ w643439 s :=
    w097967 s w765068 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := w274724 s w765068 hz
  refine ⟨a, P, w832893 ?_ fun j => ?_⟩
  · rw [w355892, hP0]
    simp
  · rw [w560257, coeff_sub, coeff_C_mul, v999184, v999184,
      ← w221277]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem w806020 : w505814 := w584972

end w439130.w906888
