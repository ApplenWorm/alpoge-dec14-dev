module
public import P.M46543
public import P.M25666
public import P.M73365
import P.M91772
import P.M91263
import P.M63737
import P.M11479
import P.M61091
import P.M29589
import P.M02613
import P.M76427

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def w867089 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma w714562 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma w792165 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (w072594 E y) = w072594 E (f ∘ y) := by
  simp [w072594, map_prod, map_sub, map_sum, map_mul]

private lemma w501178 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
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

private lemma w124649 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : w012249 p →+* Ω) (z : w012249 p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (w501178 ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : w012249 p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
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

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w099461
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0) (w573381 : 0 < -w698702 v (w420111 W) ∧ -w698702 v (w420111 W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ))
    (κ : w012249 p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), w698702 v q = -w698702 v (w420111 W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      w087859 P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := w867089 p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (w258430 i.1 p : ℂ) * w709496 i.1 p i.2 τ
  have w354342 : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧ w935909 p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := w445303 i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (w258430 i.1 p : ℂ) * w709496 i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, w714562 g hb, ↓reduceIte]
      rw [w144036 i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := w350212 (w012249 p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 w354342 hinv
  obtain ⟨E, w109029, w400209, w837062⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        w072594 E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (w012249 p).subtype (w949631 τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β w393177 w152810 using w354342
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (w012249 p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, w393177 i r⟩
  have hS : ∀ i, w166815 p p (Ξ i) ((S i).map (w012249 p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (w152810 i).2 τ
  obtain ⟨c, hc0, hc⟩ := w543800
  have w365541 := w260765 hp0 E Ξ S hS H w837062 c hc0 hc
  let w904413 : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (w258430 i.1 p : L) * w267276 P.e i.1 i.2
  have w610478 : w949631 P.τ = ι (algebraMap F L (w420111 W)) := by
    obtain ⟨Λ₀, w833291, hτ, -⟩ := P.lattice
    have w870431 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [w432647 w513829 _ w870431 Λ₀ w833291 P.τ hτ]
    simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have w306972 : ι.comp κ = (w012249 p).subtype := RingHom.ext hκ
  have hyL : w072594 E w904413 =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (w420111 W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [w792165, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (w420111 W))) =
        Polynomial.eval₂RingHom (w012249 p).subtype (w949631 P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← w306972]) (by simp [w610478])
    have e2 : ⇑ι ∘ w904413 = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [w904413, Ξ, hb]
      · simp [w904413, Ξ, hb, w667558 hΔ P i.1 hb]
    rw [e1, e2, w837062]
  let w475215 : w012249 p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (w420111 W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (w904413 i)
  have hy : w072594 E y = MvPolynomial.map (Polynomial.eval₂RingHom w475215 J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [w792165, MvPolynomial.map_map] at h
    have w694113 : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (w420111 W))) =
        Polynomial.eval₂RingHom w475215 J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ w904413 from rfl, h, w694113]
  have hκν : ∀ z, 0 ≤ ν (w475215 z) := w124649 ν w475215
  have he : 0 < w191320 (F := F) w := by
    unfold w191320
    exact Ideal.ramificationIdx_pos _ _
  have w712130 : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((w191320 (F := F) w * w698702 v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), w835629 hwv]
  set Λ₀ : ℝ := max Λ 0 with w833291
  have w020465 : 0 ≤ Λ₀ := le_max_right _ _
  have w131366 : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, w400209⟩
  set Λ₁ : ℝ := E.card * Λ₀ with w424689
  have w017967 : 0 ≤ Λ₁ := mul_nonneg w131366.le w020465
  obtain ⟨q, hq, w157028, w814094⟩ := w403473 v w573381.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have w190203 : q ≠ 0 := by
    rintro rfl
    have h0 : w698702 v (0 : F) = 0 := by simp [w698702]
    have := w573381.1
    rw [h0] at hq
    omega
  have w036682 : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ w698702 v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [w712130 d hd, WithTop.coe_le_coe]
    push_cast
    have w472461 : (⌈Λ₁⌉₊ : ℝ) ≤ (w698702 v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (w191320 (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (w698702 v d : ℝ) := le_trans (Nat.cast_nonneg _) w472461
    nlinarith [Nat.le_ceil Λ₁]
  have w480260 : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 w190203)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact w480260 hx.symm
  set ℓ : ℝ := (w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W) : ℤ) / p with hℓ
  have w122429 : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-w698702 v (w420111 W) : ℤ) : ℝ) := by exact_mod_cast w573381.1
    have h2 : (0 : ℝ) < (w191320 (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have w035228 : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, w712130 q w190203, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [w035228]
    exact_mod_cast w122429
  have w513829 : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨w157028, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * w420111 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * w420111 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact w036682 _ h0 ((w814094 D hD).resolve_left h0)
  obtain ⟨D₀, w341762⟩ := w232980 ν w475215 hκν E H S hp0 c w365541 hxpos hy w017967 w513829
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with w731726
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ w122429] at h1
    push_cast
    nlinarith
  have w220495 : ∀ (a : w012249 p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (w475215 a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, w035228, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), w475215 (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) w122429.le)) (w220495 _ r)
  obtain ⟨e, heE, w159470⟩ := w821130 ν w400209 (y := fun i => x ^ p * y i)
    (z := z) hz w017967 (w341762 D₁ (le_max_left _ _))
  have w360745 : Λ₁ / E.card = Λ₀ := by
    rw [w424689]
    field_simp
  obtain ⟨g, hg⟩ := w109029 e heE
  refine ⟨q, x, g, hq, hx, w035228, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have w055743 : b ≠ 0 := w714562 g ha
  have w429416 : e (k, a) = (k, b) := (hg (k, a)).symm
  have w639332 : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : w166815 p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (w258430 k p : ℂ) * w709496 k p b τ :=
        funext fun τ => by simp [Ξ, w055743]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := w166815.v633342 hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := w159470 (k, a)
  rw [w360745, w429416] at hm
  have w723407 : y (k, a) = algebraMap L Ω ((w258430 k p : L) * w267276 P.e k a) := by
    simp [y, w904413, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), w475215 (β' r) * x ^ r := by
    simp [z, w639332]
  have hsplit : algebraMap L Ω ((w258430 k p : L) * w267276 P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), w475215 (β' i) * x ^ i := by
    rw [w723407, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [w475215, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (w220495 _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') w122429.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end w387988
