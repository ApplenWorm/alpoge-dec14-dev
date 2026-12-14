import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w991757

open NumberField Module
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem w755921 [NumberField F] (w : FinitePlace F) (x : F) (h : w x < 1) : w x ≤ 1 / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp := FinitePlace.pos_iff (w := w) |>.mpr hx
  have h1 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hp, h⟩
  rw [← FinitePlace.norm_embedding_eq] at h1
  have := FinitePlace.two_le_norm_of_one_lt_norm F _ h1
  rw [FinitePlace.norm_embedding_eq, map_inv₀] at this
  rw [le_inv_comm₀ (by norm_num) hp] at this
  simpa using this

def w923080 {O : Subring F} {R : Type} [CommRing R] [Algebra O R] (φ : R →ₐ[O] F) (h : ∀ r, φ r ∈ O) :
    R →ₐ[O] O where
  toRingHom := φ.toRingHom.codRestrict O h
  commutes' c := Subtype.ext (φ.commutes c)

@[simp] theorem w924210 {O : Subring F} {R : Type} [CommRing R] [Algebra O R] (φ : R →ₐ[O] F)
    (h : ∀ r, φ r ∈ O) (r : R) : (w923080 φ h r : F) = φ r := rfl

def v142819 [NumberField F] (w : FinitePlace F) {O : Subring F} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (t : ℝ)
    (ht : 0 ≤ t) : Ideal O where
  carrier := {x | w (x : F) ≤ t}
  zero_mem' := by simpa using ht
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (FinitePlace.add_le w _ _).trans (max_le ha hb)
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at *
    have := (hO c).1 c.2
    calc w (c : F) * w (x : F) ≤ 1 * t := by gcongr
      _ = t := one_mul t

theorem v903242 [NumberField F] (w : FinitePlace F) {O : Subring F} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (x : O) : x ∈ v142819 w hO t ht ↔ w (x : F) ≤ t := Iff.rfl

theorem w109853 {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Algebra.FormallyUnramified O R]
    (φ ψ : R →ₐ[O] O) (J w153466 : Ideal O) (w513829 : J ^ 2 ≤ w153466) (h : ∀ r, φ r - ψ r ∈ J) :
    ∀ r, φ r - ψ r ∈ w153466 := by
  let K : Ideal (O ⧸ w153466) := J.map (Ideal.Quotient.mk w153466)
  have hK : K ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact w513829
  have := Algebra.FormallyUnramified.comp_injective (R := O) (A := R) K hK
    (a₁ := (Ideal.Quotient.mkₐ O w153466).comp φ) (a₂ := (Ideal.Quotient.mkₐ O w153466).comp ψ) (by
      ext r
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem _ (h r))
  intro r
  have := congrArg (fun f => f r) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this

theorem v830809 [NumberField F] (w : FinitePlace F) {O : Subring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : F) (hx : IsIntegral O x) : w x ≤ 1 := by
  let V : ValuationSubring F :=
    { O with
      mem_or_inv_mem' := fun y => by
        rcases le_total (w y) 1 with h | h
        · exact Or.inl ((hO y).2 h)
        · right; show y⁻¹ ∈ O; rw [hO, map_inv₀]; exact inv_le_one_of_one_le₀ h }
  have : IsIntegral V x := hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact (hO _).1 y.2


theorem w853957 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra R F] {n : ℕ}
    (φ : Fin n → S →ₐ[R] F) (i : Fin n)
    (c : ∀ j, j ≠ i → ∃ s : S, φ i s = 1 ∧ φ j s = 0) : ∃ s, φ i s = 1 ∧ ∀ j ≠ i, φ j s = 0 := by
  classical
  choose s hs using c
  refine ⟨∏ j, if h : j = i then 1 else s j h, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_eq_one
    intro j _
    split_ifs with h
    · simp
    · exact (hs j h).1
  · intro k hk
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp only [hk, ↓reduceDIte]
    exact (hs k hk).2

theorem w450615 {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {n : ℕ}
    (e : R ≃ₐ[O] (Fin n → O)) : Module.Finite O R ∧ Algebra.FormallyUnramified O R :=
  ⟨Module.Finite.of_surjective e.symm.toAlgHom.toLinearMap e.symm.surjective,
    Algebra.FormallyUnramified.of_equiv e.symm⟩

theorem w772624 [NumberField F] {n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F)
    (I : Ideal A) (w : FinitePlace F) (hinj : Function.Injective χ)
    (hI : ∀ a, a ∈ I ↔ ∀ i, χ i a = 0)
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (w477261 : Submodule.span F (B : Set A) = ⊤) :
    (Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)) →
      (∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) := by
  classical
  let w425340 : Fin n → (B →ₐ[O] F) := fun i => ((χ i).restrictScalars O).comp B.val
  have w039761 : ∀ i x, w425340 i x = χ i x.1 := fun _ _ => rfl
  have w441061 : ∀ x : B, x ∈ I.comap B.val ↔ ∀ i, w425340 i x = 0 := fun x => hI x.1
  have w713276 : ∀ i j, i ≠ j → ∃ f : B, χ i f.1 ≠ χ j f.1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    apply hij
    apply hinj
    have := LinearMap.ext_on w477261 (f := (χ i).toLinearMap) (g := (χ j).toLinearMap)
      (fun y hy => hc ⟨y, hy⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x
  rintro ⟨hfin, hunr⟩
  let ψ : Fin n → ((B ⧸ I.comap B.val) →ₐ[O] F) := fun i =>
    Ideal.Quotient.liftₐ _ (w425340 i) (fun x hx => (w441061 x).1 hx i)
  have hψ : ∀ i x, ψ i (Ideal.Quotient.mk _ x) = χ i x.1 := fun _ _ => rfl
  have w700477 : ∀ i (x : B), w (χ i x.1) ≤ 1 := by
    intro i x
    apply v830809 w hO
    rw [← hψ]
    exact (Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk _ x)).map (ψ i)
  refine fun i => ⟨fun f hf => w700477 i ⟨f, hf⟩, fun j hji => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨f, hf⟩ := w713276 i j hji.symm
  have hmem : ∀ k r, ψ k r ∈ O := by
    intro k r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hψ]
    exact (hO _).2 (w700477 k x)
  let θ : Fin n → ((B ⧸ I.comap B.val) →ₐ[O] O) := fun k => w923080 (ψ k) (hmem k)
  have hθ : ∀ k x, (θ k (Ideal.Quotient.mk _ x) : F) = χ k x.1 := fun _ _ => rfl
  have key : ∀ m : ℕ, ∀ r, θ i r - θ j r ∈ v142819 w hO ((1 / 2) ^ (m + 1)) (by positivity) := by
    intro m
    induction m with
    | zero =>
      intro r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [v903242]
      push_cast
      rw [hθ, hθ, pow_one]
      apply w755921
      refine lt_of_le_of_ne ?_ (hc x.1 x.2)
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le w _ _).trans (max_le (w700477 i x) ?_)
      rw [map_neg_eq_map]
      exact w700477 j x
    | succ m ih =>
      have := hunr
      refine w109853 (θ i) (θ j) _ _ ?_ ih
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      rw [v903242] at *
      push_cast
      rw [map_mul]
      calc w (a : F) * w (b : F) ≤ (1 / 2) ^ (m + 1) * (1 / 2) ^ (m + 1) := by
            gcongr
        _ = (1 / 2) ^ (m + 1 + (m + 1)) := by rw [← pow_add]
        _ ≤ (1 / 2) ^ (m + 1 + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply hf
  by_contra hne'
  have hpos : 0 < w (χ i f.1 - χ j f.1) := FinitePlace.pos_iff.2 (sub_ne_zero.2 hne')
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have := key m (Ideal.Quotient.mk _ f)
  rw [v903242] at this
  push_cast at this
  rw [hθ, hθ] at this
  have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith


theorem w598569 [NumberField F] {n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F)
    (I : Ideal A) (w : FinitePlace F) (hinj : Function.Injective χ)
    (hI : ∀ a, a ∈ I ↔ ∀ i, χ i a = 0)
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (w477261 : Submodule.span F (B : Set A) = ⊤) :
    (∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) →
      (Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)) := by
  classical
  let w425340 : Fin n → (B →ₐ[O] F) := fun i => ((χ i).restrictScalars O).comp B.val
  have w039761 : ∀ i x, w425340 i x = χ i x.1 := fun _ _ => rfl
  have w441061 : ∀ x : B, x ∈ I.comap B.val ↔ ∀ i, w425340 i x = 0 := fun x => hI x.1
  have w713276 : ∀ i j, i ≠ j → ∃ f : B, χ i f.1 ≠ χ j f.1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    apply hij
    apply hinj
    have := LinearMap.ext_on w477261 (f := (χ i).toLinearMap) (g := (χ j).toLinearMap)
      (fun y hy => hc ⟨y, hy⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x
  intro hm
  have w700477 : ∀ i (x : B), w (χ i x.1) ≤ 1 := fun i x => (hm i).1 x.1 x.2
  let θ : Fin n → (B →ₐ[O] O) := fun k => w923080 (w425340 k) (fun x => (hO _).2 (w700477 k x))
  have hcomp : ∀ k (c d : O) (x : B),
      w425340 k (c • (x - algebraMap O B d)) = (c : F) * (χ k x.1 - d) := by
    intro k c d x
    rw [map_smul, map_sub, AlgHom.commutes, w039761, Algebra.smul_def]
    rfl
  have hs : ∀ i, ∃ s : B, w425340 i s = 1 ∧ ∀ j ≠ i, w425340 j s = 0 := by
    intro i
    apply w853957 w425340 i
    intro j hji
    obtain ⟨f, hf, h1⟩ := (hm i).2 j hji
    have hu0 : χ i f - χ j f ≠ 0 := by
      intro h
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    have w457044 : (χ i f - χ j f)⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, h1]; simp)
    have w759742 : χ j f ∈ O := (hO _).2 (w700477 j ⟨f, hf⟩)
    refine ⟨(⟨_, w457044⟩ : O) • (⟨f, hf⟩ - algebraMap O B ⟨χ j f, w759742⟩), ?_, ?_⟩
    · rw [hcomp]
      exact inv_mul_cancel₀ hu0
    · rw [hcomp]
      show _ * (χ j f - χ j f) = 0
      simp
  choose s hs1 w344415 using hs
  let Φ : B →ₐ[O] (Fin n → O) := AlgHom.pi θ
  have hΦ : ∀ x k, (Φ x k : F) = w425340 k x := fun _ _ => rfl
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ l, y l • s l, ?_⟩
    funext k
    apply Subtype.ext
    rw [hΦ, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single k]
    · rw [hs1, Algebra.smul_def, mul_one]
      rfl
    · intro l _ hl
      rw [w344415 l k hl.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have w812692 : RingHom.ker Φ = I.comap B.val := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_comap, hI]
    constructor
    · intro h k
      have := congrArg (fun z => ((z k : O) : F)) h
      simp only [hΦ, w039761, Pi.zero_apply, ZeroMemClass.coe_zero] at this
      exact this
    · intro h
      funext k
      apply Subtype.ext
      exact h k
  have e : (B ⧸ I.comap B.val) ≃ₐ[O] (Fin n → O) :=
    (Ideal.quotientEquivAlgOfEq O w812692.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  exact w450615 e


end w991757

theorem w991757 : w384882 := by
  intro _ F _ _ g n A χ I w hinj hI
  constructor
  · rintro ⟨ι, μ, O, B, h1, h2, h3, h4, h5, w911673, h7⟩
    exact ⟨ι, μ, O, B, h1, h2, h3, h4, h5, w991757.w772624 χ I w hinj hI O B h2 h4 ⟨w911673, h7⟩⟩
  · rintro ⟨ι, μ, O, B, h1, h2, h3, h4, h5, w911673⟩
    obtain ⟨h7, w376869⟩ := w991757.w598569 χ I w hinj hI O B h2 h4 w911673
    exact ⟨ι, μ, O, B, h1, h2, h3, h4, h5, h7, w376869⟩

end w439130.w285463
