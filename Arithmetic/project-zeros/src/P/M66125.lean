module

public import P.M91504
public import P.M99929
public import P.M09036
public import P.M16074
public import P.M48304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w778461

def v224228 (p : v921748 L) (τ : L ≃ₐ[ℚ] L) : v921748 L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem w417932 (p : v921748 L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (v224228 p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem w243453 (p : v921748 L) (τ : L ≃ₐ[ℚ] L) :
    (v224228 p τ).1.v113605 = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem w009988 (p : v921748 L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (v224228 p τ).1.v113605) := by
  have hr : (v224228 p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [w417932, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (v224228 p τ).1.ι.range := (congrArg (fun S : Subring (w637941 (v224228 p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (v224228 p τ).1.v113605) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (v224228 p τ).1.ι).toEquiv).symm

theorem w770158 (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have w203449 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← w203449] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem w342540 (p : v921748 L) {τ τ' : L ≃ₐ[ℚ] L}
    (w441061 : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← w441061] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem w668275 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (v224228 E.p τ).1.v113605 : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := v690086.w993584.w219854 (v224228 E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ w008867 L (v224228 E.p τ).1.P (v224228 E.p τ).1.v113605
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem w095285 (E : w541013 L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have w372449 : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 w372449
    _ ≤ E.Z := E.pow_le

theorem w239084 (E : w541013 L) {k : ℕ} (hk : k ≤ 10) : E.w.w809109 ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.w809109 := (v602443.w451471 E.w.w949725 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.w490487

theorem w388996 (E : w541013 L) (hE : E.v364617 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.w472339, ?_⟩
  simpa using hE.2.1

theorem w124169 {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : w358406 b c)
    (w230147 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (w197232 : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, w279692⟩ := hb.v153612 w197232
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have w110546 : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 w197232
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have w432456 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact w110546
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * w154501 b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.w007330 _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (w279692 _).trans (mul_le_mul_of_nonneg_left w432456 (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end w778461

open w778461

theorem w003611 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' w441061 => ?_⟩
  have hb := v602443.w451471 E.w.w949725 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, w115161, hneg⟩ := v690086.w993584.w174603 _ hb (v224228 E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨w081952, hZT⟩ := w388996 E hE
  have w857782 : 1 ≤ E.sc.T := le_trans w081952 hZT
  let w024310 : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (v224228 E.p τ).1.ι (w024310 v) = (v224228 E.p τ).1.ι (ul v) := by
    intro v
    by_cases w573381 : v = v₁
    · subst w573381
      simp only [w024310, Function.update_self, hv₁, map_one]
    · simp only [w024310, Function.update_of_ne w573381]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have w376249 : Function.Injective (fun v => E.p.1.ι (τ • w024310 v)) := by
    intro v w hvw
    have h' : (v224228 E.p τ).1.ι (w024310 v) = (v224228 E.p τ).1.ι (w024310 w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), w024310 v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases w573381 : v = v₁
    · subst w573381
      simp only [w024310, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [w024310, Function.update_of_ne w573381] at hn
      exact hneg v n hn
  have w633204 : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact w668275 E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, w024310, ?_, ?_, ?_, le_trans w633204 hZT, w376249, ?_, ?_, ?_, ?_⟩
  · simp only [w024310, Function.update_of_ne hc₀, h0]
  · simp only [w024310, Function.update_self]
  · rw [w009988 E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact w376249 (w342540 E.p w441061 hvw)
  · exact fun v n hn => w770158 τ (hnn v) n hn
  · exact fun v n hn => w770158 τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ w857782 (by norm_num))
    by_cases w573381 : v = v₁
    · subst w573381
      simp only [w024310, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ w857782
    · simp only [w024310, Function.update_of_ne w573381]
      calc NumberField.house (ul v : L) ≤ E.w.w809109 ^ 5 * ((E.p.1.P : ℕ) : ℝ) := w115161 v
        _ ≤ E.Z * E.Z := mul_le_mul (w239084 E (by norm_num)) (w095285 E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem w474261 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' w441061 => ?_⟩
  have hb := v602443.w451471 E.w.w949725 1
  obtain ⟨w081952, hZT⟩ := w388996 E hE
  have w857782 : 1 ≤ E.sc.T := le_trans w081952 hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (v224228 E.p σ).1.v113605.IsMaximal := fun σ =>
    (w791498 ((v224228 E.p σ).1.P : ℕ) (v224228 E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (v224228 E.p σ).1.v113605 ≠ ⊥ := by
    intro σ h
    have hmem : (((v224228 E.p σ).1.P : ℕ) : 𝓞 L) ∈ (v224228 E.p σ).1.v113605 := w575112 _
    rw [h, Ideal.mem_bot] at hmem
    exact (v224228 E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have w713276 : (v224228 E.p τ).1.v113605 ≠ (v224228 E.p τ').1.v113605 := by
    rw [w243453, w243453]; exact w441061
  have htop := (hmax τ).coprime_of_ne (hmax τ') w713276
  have w261428 : (1 : 𝓞 L) ∈ (v224228 E.p τ).1.v113605 ⊔ (v224228 E.p τ').1.v113605 := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 w261428
  have w622759 : (v224228 E.p τ).1.v113605 * (v224228 E.p τ').1.v113605 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((v224228 E.p τ).1.v113605 * (v224228 E.p τ').1.v113605) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (w668275 E τ) (w668275 E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := w124169 _ hb (w239084 E (by norm_num)) w622759 hN a
  have w399561 : (v224228 E.p τ).1.v113605 * (v224228 E.p τ').1.v113605 ≤ (v224228 E.p τ).1.v113605 :=
    Ideal.mul_le_inf.trans inf_le_left
  have w400025 : (v224228 E.p τ).1.v113605 * (v224228 E.p τ').1.v113605 ≤ (v224228 E.p τ').1.v113605 :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (v224228 E.p τ).1.v113605 := w399561 hya
  have hy2 : y - a ∈ (v224228 E.p τ').1.v113605 := w400025 hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have w415551 : y ∈ RingHom.ker (v224228 E.p τ).1.ι := by
      have h := (v224228 E.p τ).1.v113605.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← w417932]
    exact RingHom.mem_ker.1 w415551
  · have w055743 : (v224228 E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (v224228 E.p τ').1.ι from hb')
    have w266925 : (v224228 E.p τ').1.ι y = (v224228 E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (v224228 E.p τ').1.ι).1 hy2
    have hab' := congrArg (v224228 E.p τ').1.ι hab
    rw [map_add, w055743, add_zero, map_one] at hab'
    exact (w417932 E.p τ' y).symm.trans (w266925.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ w857782 (by norm_num)

end w920300.w541013

end
