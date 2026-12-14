module
public import P.M58566
public import P.M25666
public import P.M73365
public import P.M61091
public import P.M33637
public import P.M78346
public import P.M65981
public import P.M07745

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w781534 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have w462571 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma w322282 {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∃ κ : w012249 p →+* L, ∀ z, ι (κ z) = z := by
  have hι : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one (w781534 p).pow_eq_one
  have hle : w012249 p ≤ ι.range := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle z))

private lemma w318006 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have w038838 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 w038838)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma w753154 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ}
    (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra w713276
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 w713276)
  have w458178 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have w220495 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg w458178 j
    exact le_add_of_nonneg_left this
  have w446516 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν w220495
  rw [w446516, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma w268768 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ : ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z)) {p : ℕ} [Fact p.Prime]
    (hν : ν (p : Ω) = 0) {ω : Ω} (hω : IsPrimitiveRoot ω p) {x₁ x₂ : Ω} {n₁ n₂ : ℕ} {l : ℝ}
    (hx₁ : ν x₁ = ((l * n₁ : ℝ) : WithTop ℝ)) (hx₂ : ν x₂ = ((l * n₂ : ℝ) : WithTop ℝ))
    {c₁ c₂ : ZMod p} (h₁ : σ' x₁ = ω ^ c₁.val * x₁) (h₂ : σ' x₂ = ω ^ c₂.val * x₂) :
    c₁ * n₂ = c₂ * n₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w561916 : x₂ ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx₂
    exact WithTop.top_ne_coe hx₂
  have w038838 : ω ≠ 0 := hω.ne_zero hp.ne'
  set y := x₁ ^ n₂ * (x₂ ^ n₁)⁻¹ with w964859
  have hy : ν y = 0 := by
    have w507341 : x₁ ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx₁
      exact WithTop.top_ne_coe hx₁
    have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ w507341) (inv_ne_zero (pow_ne_zero _ w561916))
    have hmul : ν y + ν (x₂ ^ n₁) = ν (x₁ ^ n₂) := by
      rw [← AddValuation.map_mul, w964859, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ w561916),
        mul_one]
    rw [AddValuation.map_pow, AddValuation.map_pow, hx₁, hx₂, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hmul
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [← hd, WithTop.coe_eq_zero]
    linear_combination hmul
  set η := ω ^ (c₁.val * n₂) * (ω ^ (c₂.val * n₁))⁻¹ with w086375
  have w180603 : σ' y - y = (η - 1) * y := by
    rw [w964859, w086375, map_mul, map_inv₀, map_pow, map_pow, h₁, h₂]
    field_simp
    ring
  have hpos := hσ y (le_of_eq hy.symm)
  rw [w180603, AddValuation.map_mul, hy, add_zero] at hpos
  have w799375 : η ^ p = 1 := by
    rw [w086375, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ p, mul_comm _ p, pow_mul ω p,
      pow_mul ω p, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have w387727 := w753154 ν hν w799375 hpos
  rw [w086375, mul_inv_eq_one₀ (pow_ne_zero _ w038838)] at w387727
  have hdvd : p ∣ c₁.val * n₂ + (p - 1) * (c₂.val * n₁) := by
    have hb : c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = p * (c₂.val * n₁) := by
      calc c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = (1 + (p - 1)) * (c₂.val * n₁) := by ring
        _ = p * (c₂.val * n₁) := by rw [Nat.add_sub_cancel' hp]
    rw [← hω.pow_eq_one_iff_dvd, pow_add, w387727, ← pow_add, hb, pow_mul, hω.pow_eq_one, one_pow]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one] at h0
  linear_combination h0

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma w127884 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : w262961 w v) {p : ℕ} (hp : p ≠ 0) (w626395 : w698702 v (6 * p : F) = 0) {Ω : Type}
    [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have w911673 : v.valuation F (6 * p : F) = 1 := by
    have w713276 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold w698702 at w626395
    rw [← WithZero.exp_log w713276, neg_eq_zero.1 w626395, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have w458281 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have w710571 : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt w458281
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, w911673] at this
    exact lt_irrefl _ this
  have w988482 : w698702 v (p : F) = 0 := by
    unfold w698702
    rw [w710571, WithZero.log_one, neg_zero]
  have w593241 : w698702 w (p : L) = 0 := by
    have := w835629 hwv (p : F)
    rwa [map_natCast, w988482, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, w593241, Int.cast_zero, WithTop.coe_zero] at this

theorem w625809
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : w478571 F L W₁ p ι ζ)
    (P₂ : w478571 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0)
    (h₁ : 0 < -w698702 v (w420111 W₁) ∧ -w698702 v (w420111 W₁) < p)
    (h₂ : 0 < -w698702 v (w420111 W₂) ∧ -w698702 v (w420111 W₂) < p)
    (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hσ : w432164 w σ)
    (hM₁ : w384601 P₁.e σ M₁) (hM₂ : w384601 P₂.e σ M₂) (Λ : ℝ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (ν : AddValuation Ω (WithTop ℝ))
      (κ : w012249 p →+* Ω) (x₁ x₂ : Ω) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
      (ε₁ ε₂ r₁ r₂ : ZMod p) (D₀ : ℕ),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ)) ∧
      (∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) ∧
      ν x₁ = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ν x₂ = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      g₁.det = 1 ∧ g₂.det = 1 ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹) ∧ M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹) ∧
      r₁ * ((-w698702 v (w420111 W₂) : ℤ) : ZMod p) = r₂ * ((-w698702 v (w420111 W₁) : ℤ) : ZMod p) ∧
      ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          w146322 κ (fun a b => ∑ i, ∑ i', m (g₂⁻¹ * ψ * g₁) i i' * β i a * β i' b)
            x₁ x₂ D) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨κ, hκ⟩ := w322282 (ι := ι) hζ
  obtain ⟨Ω, _, _, _, ν, σ', hν, w347597, w312890, w097013⟩ := w807798 hσ
  obtain ⟨Λ₁, w424689⟩ := w775958 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
    w146387 w403273 w376242 hΔ₁ hp hζ P₁ hwv w626395 h₁ σ hσ M₁ hM₁ ν hν σ' w347597 w312890 κ hκ
  obtain ⟨Λ₂, w760597⟩ := w775958 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
    w146387 w403273 w376242 w214667 hp hζ P₂ hwv w626395 h₂ σ hσ M₂ hM₂ ν hν σ' w347597 w312890 κ hκ
  obtain ⟨w907948, w027480⟩ := w200950 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659
    w146387 w403273 w376242 hΔ₁ w214667 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv w626395 h₁ h₂ ν hν κ hκ Λ
  set Λ' := max Λ₁ (max Λ₂ w907948) with w827815
  obtain ⟨q₁, x₁, g₁, hq₁, w310846, hx₁, hm₁⟩ := w099461 w144036 w445303 w541321 w638893 w328628 w350212 w149453
    w725057 w417243 w513829 w410659 w146387 w403273 w376242 hΔ₁ hp hζ P₁ hwv w626395 h₁ ν hν κ hκ Λ'
  obtain ⟨q₂, x₂, g₂, hq₂, w652328, hx₂, hm₂⟩ := w099461 w144036 w445303 w541321 w638893 w328628 w350212 w149453
    w725057 w417243 w513829 w410659 w146387 w403273 w376242 w214667 hp hζ P₂ hwv w626395 h₂ ν hν κ hκ Λ'
  obtain ⟨ε₁, c₁, hε₁, w633291, w331259⟩ := w424689 q₁ x₁ g₁ hq₁ w310846 (hm₁.mono (le_max_left _ _))
  obtain ⟨ε₂, c₂, hε₂, w193194, w520702⟩ := w760597 q₂ x₂ g₂ hq₂ w652328
    (hm₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨D₀, hD⟩ := w027480 x₁ x₂ g₁ g₂ hx₁ hx₂
    (hm₁.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with w231089
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with w569936
  have w557112 : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    intro g
    have h := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h
    exact h.symm
  have hu₁ : IsUnit G₁.det := by rw [w557112 g₁]; exact isUnit_one
  have hu₂ : IsUnit G₂.det := by rw [w557112 g₂]; exact isUnit_one
  have hinv : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p))⁻¹.det = 1 := by
    intro g
    rw [Matrix.det_nonsing_inv, w557112 g, Ring.inverse_one]
  set ω : Ω := algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩)
    with w492303
  have w049410 : IsPrimitiveRoot (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) (by rw [hκ]; exact w781534 p)
      ι.injective
  have hω : IsPrimitiveRoot ω p := w049410.map_of_injective (algebraMap L Ω).injective
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hl : ∀ k : ℕ, (((w191320 (F := F) w : ℝ) * ((k : ℤ) : ℝ) / p : ℝ) : WithTop ℝ) =
      (((w191320 (F := F) w / p : ℝ) * k : ℝ) : WithTop ℝ) := by
    intro k
    congr 1
    push_cast
    ring
  have w681869 := hx₁
  have hx₂' := hx₂
  rw [hn₁, hl] at w681869
  rw [hn₂, hl] at hx₂'
  have hc := w268768 ν σ' w097013 (w127884 hwv hpP.ne_zero w626395 ν hν) hω
    w681869 hx₂' w633291 w193194
  have hκν : ∀ z, (0 : WithTop ℝ) ≤ ν (((algebraMap L Ω).comp κ) z) := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_of_eq (w318006 ν hp0 hω.pow_eq_one).symm
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : w012249 p) = 0 := rfl
      rw [h, map_zero, AddValuation.map_zero]
      exact le_top
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : w012249 p) = 1 := rfl
      rw [h, map_one, AddValuation.map_one]
    | add x y hx hy ihx ihy =>
      have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : w012249 p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add]
      exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
    | neg x hx ih =>
      have h : (⟨-x, Subring.neg_mem _ hx⟩ : w012249 p) = -⟨x, hx⟩ := rfl
      rw [h, map_neg, AddValuation.map_neg]
      exact ih
    | mul x y hx hy ihx ihy =>
      have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : w012249 p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, AddValuation.map_mul]
      exact add_nonneg ihx ihy
  refine ⟨Ω, inferInstance, inferInstance, ν, (algebraMap L Ω).comp κ, x₁, x₂, G₁⁻¹, G₂⁻¹, ε₁, ε₂,
    c₁, c₂, D₀, hν, hκν, hx₁, hx₂, hinv g₁, hinv g₂, hε₁, hε₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv G₁ hu₁]
    exact w331259
  · rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact w520702
  · rw [hn₁, hn₂]
    push_cast
    linear_combination -hc
  · intro D hD'
    rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hD D hD'

end w387988
