module
public import P.M46543
public import P.M25666
import P.M29589
import P.M91905
import P.M76427

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w384233 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h1 := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h1
    exact h1.symm
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma w252220 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : 0 ≤ ν ω := by
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one] at h
  induction hc : ν ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe c =>
    rw [hc, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_zero] at h
    rw [(mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma w550605 {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} [Fact p.Prime] (κ : w012249 p →+* Ω)
    (z : w012249 p) : 0 ≤ ν (κ z) := by
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine w252220 ν (Fact.out : p.Prime).pos ?_
    rw [← map_pow, ← map_one κ]
    refine congrArg κ (Subtype.ext ?_)
    change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  | zero =>
    change 0 ≤ ν (κ 0)
    rw [map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    change 0 ≤ ν (κ 1)
    rw [map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    change 0 ≤ ν (κ (⟨x, hx⟩ + ⟨y, hy⟩))
    rw [map_add]
    exact AddValuation.map_le_add ν ihx ihy
  | neg x hx ih =>
    change 0 ≤ ν (κ (-⟨x, hx⟩))
    rwa [map_neg, AddValuation.map_neg]
  | mul x y hx hy ihx ihy =>
    change 0 ≤ ν (κ (⟨x, hx⟩ * ⟨y, hy⟩))
    rw [map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

private lemma w831422 {Ω A : Type} [Field Ω] [CommRing A]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (hκ : ∀ z, 0 ≤ ν (κ z)) {x : Ω} (hx : 0 ≤ ν x)
    (Q : Polynomial A) : 0 ≤ ν (Q.eval₂ κ x) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine AddValuation.map_le_sum ν fun i _ => ?_
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (hκ _) (nsmul_nonneg hx i)

private lemma w509361 {A : Type} [CommRing A] {S₀ S₁ J : PowerSeries A}
    (h : S₀ * S₀ = J * S₁) {n : ℕ} {a₀ a₁ b : Polynomial A}
    (h₀ : ∀ d < n, a₀.coeff d = PowerSeries.coeff d S₀)
    (h₁ : ∀ d < n, a₁.coeff d = PowerSeries.coeff d S₁)
    (hb : ∀ d < n, b.coeff d = PowerSeries.coeff d J) :
    Polynomial.X ^ n ∣ a₀ * a₀ - b * a₁ := by
  refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
  have key : ∀ (u v : Polynomial A) (U V : PowerSeries A),
      (∀ d < n, u.coeff d = PowerSeries.coeff d U) → (∀ d < n, v.coeff d = PowerSeries.coeff d V) →
      (u * v).coeff d = PowerSeries.coeff d (U * V) := by
    intro u v U V hu w573381
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
    rw [hu _ (by omega), w573381 _ (by omega)]
  rw [Polynomial.coeff_sub, key _ _ _ _ h₀ h₀, key _ _ _ _ hb h₁, h, sub_self]

private lemma w428735 {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : w935909 1 1 w949631 fun i => (c i : ℂ)) :
    w166815 p p w949631 (PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : ℂ) else 0) := by
  intro τ
  have hq : Function.Periodic.qParam p (τ : ℂ) ^ p =
      Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hinj : Function.Injective fun i : ℕ => p * i := mul_right_injective₀ hp.ne'
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro r hr
    have hr' : ¬ p ∣ r := fun ⟨i, hi⟩ => hr ⟨i, hi.symm⟩
    simp [hr']
  · have h := hc.2 τ
    rw [pow_one, ← hq] at h
    convert h using 1
    funext i
    simp [Nat.mul_div_cancel_left _ hp, pow_mul]

private lemma w213879 (w638893 : w964972) {p : ℕ} [Fact p.Prime] {c : ℕ → ℤ}
    (hc : w935909 1 1 w949631 fun i => (c i : ℂ)) (b : Fin 2 → ZMod p)
    {β₀ β₁ : ℕ → w012249 p}
    (h₀ : w935909 p p (fun τ => w258430 0 p * w709496 0 p b τ) fun i => β₀ i)
    (h₁ : w935909 p p (fun τ => w258430 1 p * w709496 1 p b τ) fun i => β₁ i) :
    PowerSeries.mk β₀ * PowerSeries.mk β₀ =
      ((PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : w012249 p) else 0) -
        1728 * PowerSeries.X ^ p) * PowerSeries.mk β₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have q₀ : w166815 p p (fun τ => w258430 0 p * w709496 0 p b τ)
      (PowerSeries.mk fun i => (β₀ i : ℂ)) := fun τ => by simpa using h₀.2 τ
  have q₁ : w166815 p p (fun τ => w258430 1 p * w709496 1 p b τ)
      (PowerSeries.mk fun i => (β₁ i : ℂ)) := fun τ => by simpa using h₁.2 τ
  have w918944 : w166815 p p (fun _ => 1) (PowerSeries.X ^ p) := by
    intro τ
    convert hasSum_single (f := fun n => PowerSeries.coeff n (PowerSeries.X ^ p : PowerSeries ℂ) *
      Function.Periodic.qParam p (τ : ℂ) ^ n) p ?_ using 1
    · simp
    · intro n hn
      simp [PowerSeries.coeff_X_pow, hn]
  have w735801 := ((w428735 hp hc).v121055 (w918944.v305283 1728)).mul hp q₁
  have w512442 := q₀.mul hp q₀
  have w990265 : (fun τ => (w258430 0 p * w709496 0 p b τ) *
      (w258430 0 p * w709496 0 p b τ)) =
      fun τ => (w949631 τ - 1728 * 1) * (w258430 1 p * w709496 1 p b τ) := by
    funext τ
    have hm : (w258430 1 p : ℂ) = (w258430 0 p : ℂ) ^ 2 := by
      simp [w258430]
    rw [hm]
    linear_combination (w258430 0 p : ℂ) ^ 2 * (w638893 p b τ).1
  rw [w990265] at w512442
  have w819663 := w166815.v633342 hp w512442 w735801
  apply PowerSeries.map_injective (w012249 p).subtype Subtype.val_injective
  have e : ∀ β : ℕ → w012249 p, (PowerSeries.mk β).map (w012249 p).subtype =
      PowerSeries.mk fun i => (β i : ℂ) := fun β => by
    ext i
    simp
  rw [map_mul, map_mul, map_sub, map_mul, map_pow, PowerSeries.map_X, map_ofNat, e, e, e, w819663,
    map_ofNat]
  congr 3
  funext r
  split_ifs <;> simp

private lemma w104032 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {y₀ y₁ J t₀ t₁ s : Ω} {Λ : WithTop ℝ} (hΛ : 0 ≤ Λ) (hy : y₀ * y₀ = J * y₁) (ht₀ : 0 ≤ ν t₀)
    (hs : 0 ≤ ν s) (h₀ : Λ ≤ ν (y₀ - t₀)) (h₁ : Λ ≤ ν (y₁ - t₁)) (h : Λ ≤ ν (t₀ * t₀ - s * t₁)) :
    Λ ≤ ν ((J - s) * y₁) := by
  have e : (J - s) * y₁ =
      (y₀ - t₀) * ((y₀ - t₀) + t₀ + t₀) + (t₀ * t₀ - s * t₁) - s * (y₁ - t₁) := by
    linear_combination -hy
  rw [e]
  refine AddValuation.map_le_sub ν (AddValuation.map_le_add ν ?_ h) ?_
  · rw [AddValuation.map_mul]
    exact le_add_of_le_of_nonneg h₀
      (AddValuation.map_le_add ν (AddValuation.map_le_add ν (hΛ.trans h₀) ht₀) ht₀)
  · rw [AddValuation.map_mul]
    exact le_add_of_nonneg_of_le hs h₁

private lemma w605943 (w328628 : w786731) (w513829 : w207341) (p : ℕ)
    [Fact p.Prime] {τ : ℍ} (hτ : w949631 τ ≠ 0) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ w709496 1 p a τ ≠ 0 := by
  rw [← w513829 τ, w383786, div_ne_zero_iff] at hτ
  have hc : w235363 τ ≠ 0 := fun h => hτ.1 (by rw [h]; norm_num)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have w713276 := (w328628 p ![1, 0] ![0, 1] ha hb (fun h => by simpa using congrFun h 0)
    (fun h => by simpa using congrFun h 0)).1 τ
  have key : ∀ a : Fin 2 → ZMod p, w102959 p a τ ≠ 0 → w709496 1 p a τ ≠ 0 := fun a h =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ h)) hτ.2
  by_cases h : w102959 p ![1, 0] τ = 0
  · exact ⟨_, hb, key _ fun h' => w713276 (h.trans h'.symm)⟩
  · exact ⟨_, ha, key _ h⟩

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem w791794 (w445303 : w032589) (w638893 : w964972)
    (w328628 : w786731) (w513829 : w207341) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0) (w573381 : 0 < -w698702 v (w420111 W) ∧ -w698702 v (w420111 W) < p)
    {Ω : Type} [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ))
    (κ : w012249 p →+* L) {c : ℕ → ℤ} (hc : w935909 1 1 w949631 fun i => (c i : ℂ))
    (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x : Ω) (g : SL(2, ℤ)),
      ν x = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W) : ℤ) / p : ℝ) : WithTop ℝ) →
      w087859 P.e ν κ x g Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (w420111 W)) * x ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have w610478 : w949631 P.τ = ι (algebraMap F L (w420111 W)) := by
    obtain ⟨Λ₀, w833291, hτ, -⟩ := P.lattice
    have w870431 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [w432647 w513829 _ w870431 Λ₀ w833291 P.τ hτ]
    simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hj0 : w420111 W ≠ 0 := by
    intro h
    have h1 := w573381.1
    simp [h, w698702] at h1
  obtain ⟨a, ha, w814983⟩ := w605943 w328628 w513829 p (τ := P.τ)
    (by rw [w610478]; exact (map_ne_zero _).2 ((map_ne_zero _).2 hj0))
  set V₀ : L := (w258430 0 p : L) * w267276 P.e 0 a with w846249
  set V₁ : L := (w258430 1 p : L) * w267276 P.e 1 a with hV₁
  have w736684 : V₁ ≠ 0 := by
    refine mul_ne_zero (by simp [w258430, hp0.ne']) fun h => w814983 ?_
    rw [← w667558 hΔ P 1 ha, h, map_zero]
  have hrel : V₀ * V₀ = (algebraMap F L (w420111 W) - 1728) * V₁ := by
    apply ι.injective
    have hm : (w258430 1 p : ℂ) = (w258430 0 p : ℂ) ^ 2 := by
      simp [w258430]
    simp only [w846249, hV₁, map_mul, map_sub, map_natCast, map_ofNat, w667558 hΔ P _ ha,
      ← w610478, hm]
    linear_combination (w258430 0 p : ℂ) ^ 2 * (w638893 p a P.τ).1
  set ℓ : ℝ := (w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W) : ℤ) / p with hℓ
  have w122429 : 0 < ℓ := by
    have h1 : (0 : ℝ) < ((-w698702 v (w420111 W) : ℤ) : ℝ) := by exact_mod_cast w573381.1
    have h2 : (0 : ℝ) < (w191320 (F := F) w : ℝ) := by
      exact_mod_cast Ideal.ramificationIdx_pos _ _
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  set Λ' : ℝ := max 0 (Λ + (w698702 w V₁ + p * ℓ)) with w827815
  refine ⟨Λ', fun x g hx hm => ?_⟩
  have hb := w384233 g ha
  obtain ⟨β₀, hβ₀, w636585⟩ := w445303 0 p _ hb
  obtain ⟨β₁, hβ₁, w371426⟩ := w445303 1 p _ hb
  lift β₀ to ℕ → w012249 p using hβ₀
  lift β₁ to ℕ → w012249 p using hβ₁
  have w819663 := w213879 w638893 hc _ w636585 w371426
  obtain ⟨D₀, w341762⟩ := hm 0 a β₀ ha w636585
  obtain ⟨D₁, w731726⟩ := hm 1 a β₁ ha w371426
  refine ⟨max (max D₀ D₁) ⌈Λ' / ℓ⌉₊, fun D hD => ?_⟩
  have h₀ := w341762 D (by omega)
  have h₁ := w731726 D (by omega)
  have htail : Λ' ≤ ((D + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ' / ℓ ≤ (D : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hD)
    rw [div_le_iff₀ w122429] at h1
    push_cast
    nlinarith
  set κ' : w012249 p →+* Ω := (algebraMap L Ω).comp κ with hκ'
  have hκν := w550605 ν κ'
  have hx0 : 0 ≤ ν x := by
    rw [hx]
    exact_mod_cast w122429.le
  have w886106 : ∀ β : ℕ → w012249 p,
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i =
        (PowerSeries.trunc (D + 1) (PowerSeries.mk β)).eval₂ κ' x := fun β => by
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    simp [hκ']
  rw [w886106] at h₀ h₁
  set B : Polynomial (w012249 p) :=
    ∑ i ∈ Finset.range (D + 1), Polynomial.monomial (p * i) (c i : w012249 p) -
      1728 * Polynomial.X ^ p with hB
  have w434634 : B.eval₂ κ' x =
      ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) - 1728 * x ^ p := by
    simp [hB, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  obtain ⟨Q, hQ⟩ := w509361 w819663 (n := D + 1)
    (a₀ := PowerSeries.trunc (D + 1) (PowerSeries.mk β₀))
    (a₁ := PowerSeries.trunc (D + 1) (PowerSeries.mk β₁)) (b := B)
    (fun d hd => by rw [PowerSeries.coeff_trunc, ite_eq_left hd])
    (fun d hd => by rw [PowerSeries.coeff_trunc, ite_eq_left hd]) (fun d hd => by
      rw [hB, Polynomial.coeff_sub, map_sub, Polynomial.finsetSum_coeff, PowerSeries.coeff_mk]
      congr 1
      · simp only [Polynomial.coeff_monomial]
        split_ifs with hpd
        · obtain ⟨i, rfl⟩ := hpd
          have hi : i < D + 1 := lt_of_le_of_lt (Nat.le_mul_of_pos_left i hp0) hd
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi), ite_eq_left rfl,
            Nat.mul_div_cancel_left _ hp0]
          intro k _ hk
          exact ite_eq_right fun h => hk (Nat.eq_of_mul_eq_mul_left hp0 h)
        · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hpd ⟨k, h.symm⟩
      · rw [← Polynomial.coeff_coe, ← map_ofNat Polynomial.C, ← map_ofNat PowerSeries.C,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X])
  have hQx := congrArg (Polynomial.eval₂ κ' x) hQ
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow] at hQx
  have w137697 := w104032 ν
    (J := (algebraMap L Ω (algebraMap F L (w420111 W)) - 1728) * x ^ p) (s := B.eval₂ κ' x)
    (WithTop.coe_nonneg.2 (le_max_left _ _)) (by
      have h := congrArg (algebraMap L Ω) hrel
      rw [map_mul _ V₀, map_mul _ _ V₁, map_sub, map_ofNat, w846249, hV₁] at h
      linear_combination (x ^ p) ^ 2 * h)
    (w831422 ν κ' hκν hx0 _) (w831422 ν κ' hκν hx0 _) h₀ h₁ (by
      rw [hQx, AddValuation.map_mul, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
      exact le_add_of_le_of_nonneg (WithTop.coe_le_coe.2 htail)
        (w831422 ν κ' hκν hx0 _))
  have e : (algebraMap L Ω (algebraMap F L (w420111 W)) - 1728) * x ^ p - B.eval₂ κ' x =
      algebraMap L Ω (algebraMap F L (w420111 W)) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) := by
    rw [w434634]
    ring
  rw [e, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, hν _ w736684, hx,
    ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add] at w137697
  refine (WithTop.add_le_add_iff_right (WithTop.coe_ne_top
    (a := (w698702 w V₁ : ℝ) + p * ℓ))).1 (le_trans ?_ w137697)
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.2 (le_max_right _ _)

end w387988
