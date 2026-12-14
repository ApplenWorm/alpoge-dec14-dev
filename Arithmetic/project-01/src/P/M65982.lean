module
public import P.M58529

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter w977985

private lemma w120473 {L K : Type*} [Field L] [Field K] [Algebra L K]
    (R : Subalgebra L K) (r : K)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ t : R, t ∉ 𝔪 ∧ r * (t : K) ∈ R) : r ∈ R := by
  let I : Ideal R :=
    { carrier := {t | r * (t : K) ∈ R}
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using R.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hx ⊢
        rw [mul_left_comm]
        exact R.mul_mem c.2 hx }
  by_contra hr
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨𝔪, w944744, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, w098450⟩ := h 𝔪 w944744
  exact ht (hle w098450)

private lemma w583998 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma w665418
    (hθ : ∀ c : w935068 g M, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ)
    (P : MvPolynomial (w935068 g M) L) : AnalyticOnNhd ℂ (w477323 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : w477323 i τ (MvPolynomial.C a : MvPolynomial (w935068 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [w029429]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : w477323 i τ (p + q) = fun z => w477323 i τ p z + w477323 i τ q z :=
      funext fun z => w498385 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : w477323 i τ (p * MvPolynomial.X c) =
        fun z => w477323 i τ p z * w304546 M τ z c := by
      funext z
      rw [w902085]
      simp [w477323, w029429]
    rw [this]
    exact hp.mul (hθ c)

private lemma w812534 (hS : w192698 i τ ρ) (a : w508860 hM ρ) (p : Polynomial L) :
    ∀ᶠ z in w725946 g,
      w912755 i τ (Polynomial.aeval a p) z = (p.map i).eval (w912755 i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, w051883 hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [w518967 hS (algebraMap L _ c) (a ^ n),
      w784208 (hM := hM) hS c, w058991 hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma w071744 (hS : w192698 i τ ρ)
    (hθ : ∀ c : w935068 g M, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ)
    (w025539 : w521579) {k : w508860 hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, w912755 i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := w137020 k
  have w432456 : ∀ᶠ z in w725946 g, w912755 i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [w812534 hS k p, w784208 (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => w477323 i τ P z - w * w477323 i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (w665418 hθ P).sub (analyticOnNhd_const.mul (w665418 hθ Q))
  have w157548 := w300931 hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, w290909 ?_⟩
    filter_upwards [w157548] with z hz
    have e : w912755 i τ k z = w477323 i τ P z / w477323 i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact w025539 g (f w) (hf w) (hex w hw)
    have w264725 := (eventually_all_finset _).2 hae
    obtain ⟨z, w922698, hz2, hz3⟩ :=
      (w264725.and ((w290909 w432456).and (w290909 w157548))).exists
    refine absurd ?_ (w922698 _ hz2)
    have e : w912755 i τ k z = w477323 i τ P z / w477323 i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma w888649 (b : w935068 g M) :
    Algebra.FiniteType (integralClosure L (w837537 hM ρ b)) (w837537 hM ρ b) := by
  classical
  let gen : w935068 g M → w837537 hM ρ b := fun c =>
    ⟨w944897 hM ρ c / w944897 hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : w508860 hM ρ) (hx : x ∈ w837537 hM ρ b),
      (⟨x, hx⟩ : w837537 hM ρ b) ∈
        Algebra.adjoin (integralClosure L (w837537 hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (w837537 hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (w837537 hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (w837537 hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (w837537 hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma w415709 {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (w944744 : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have w460497 : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    have h := congrArg σ hd
    rw [map_mul, hc, zero_mul, map_one] at h
    exact zero_ne_one h
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra C ℂ := σ.toAlgebra
  let q : R →ₐ[C] R ⧸ 𝔪 := Ideal.Quotient.mkₐ C 𝔪
  have : Algebra.FiniteType C (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective C 𝔪)
  have : Module.Finite C (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing C (R ⧸ 𝔪)
  have : Algebra.IsAlgebraic C (R ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have hq : ∀ c : C, algebraMap C (R ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap C R c) :=
    fun c => (q.commutes c).symm
  have w871451 : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply w944744.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 w871451
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 w460497
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma w642269 (hS : w192698 i τ ρ)
    (hθ : ∀ c : w935068 g M, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ)
    (w025539 : w521579) (b : w935068 g M) (𝔪 : Ideal (w837537 hM ρ b))
    (w944744 : 𝔪.IsMaximal) :
    ∃ φ : w837537 hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a) ∧
      (∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
        ∀ᵐ z, w912755 i τ (k : w508860 hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have w238380 : ∀ c : integralClosure L (w837537 hM ρ b),
      IsAlgebraic L ((c : w837537 hM ρ b) : w508860 hM ρ) := fun c =>
    (IsIntegral.map (w837537 hM ρ b).val c.2).isAlgebraic
  have w402071 : ∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (w837537 hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (w837537 hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : w837537 hM ρ b) : w508860 hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : w837537 hM ρ b) : w508860 hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (w238380 c)
    let d₀ : w837537 hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, w402071 d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (w837537 hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, w912755 i τ ((c : w837537 hM ρ b) : w508860 hM ρ) z = w :=
    fun c => w071744 hS hθ w025539 (w238380 c)
  choose σf w936621 using hconst
  have w519287 : ∀ a : L, σf (algebraMap L (integralClosure L (w837537 hM ρ b)) a) = i a :=
    fun a => w583998 (w936621 _) (w290909 (w784208 (hM := hM) hS a))
  let σ : integralClosure L (w837537 hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using w519287 1
      map_mul' := fun x y => w583998 (w936621 (x * y)) (by
        filter_upwards [w936621 x, w936621 y, w290909 (w518967 hS
          ((x : w837537 hM ρ b) : w508860 hM ρ)
          ((y : w837537 hM ρ b) : w508860 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using w519287 0
      map_add' := fun x y => w583998 (w936621 (x + y)) (by
        filter_upwards [w936621 x, w936621 y, w290909 (w051883 hS
          ((x : w837537 hM ρ b) : w508860 hM ρ)
          ((y : w837537 hM ρ b) : w508860 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (w837537 hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (w837537 hM ρ b)) (w837537 hM ρ b) :=
    w888649 b
  obtain ⟨φ, w744408, w441061⟩ := w415709 hinv σ 𝔪 w944744
  refine ⟨φ, fun a => ?_, fun k hk => ?_, w441061⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (w837537 hM ρ b))
      (w837537 hM ρ b) a]
    exact (w744408 _).trans (w519287 a)
  · filter_upwards [w936621 ⟨k, w402071 k hk⟩] with z hz
    exact hz.trans (w744408 ⟨k, w402071 k hk⟩).symm

theorem w740111 : w797020 := by
  intro hAn w025539 w115381 w228464 w820612 g
  obtain ⟨M₁, hM₁, hP⟩ := w228464 g
  obtain ⟨M₂, hM₂, hL⟩ := w820612 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, w793133⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : w935068 g M, AnalyticOnNhd ℂ (fun z => w304546 M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : w192698 i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, w115381 g M τ hτ L i⟩
  refine w120473 (w837537 hM ρ b) (r : w508860 hM ρ) fun 𝔪 w944744 => ?_
  obtain ⟨φ, w330347, w369406, w441061⟩ := w642269 hS hθ w025539 b 𝔪 w944744
  obtain ⟨z₀, hz₀, w700271⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ w330347 w369406
  have hU : IsOpen {z : Fin g → ℂ | w304546 M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, w098450⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ w330347 w369406 hz₀ w700271 r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae w793133⟩
  refine ⟨t, fun ht => hφt ((w441061 t).2 ht), ?_⟩
  rw [w098450]
  exact s.2

end w439130.w611278
