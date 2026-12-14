module
public import P.M73159
public import P.M90161
public import P.M59972
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.v690086.w993584
open w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w219854 (p : v921748 L) :
    Ideal.absNorm p.1.v113605 = (p.1.P : ℕ) ^ w008867 L p.1.P p.1.v113605 ∧
      1 ≤ w008867 L p.1.P p.1.v113605 ∧ w008867 L p.1.P p.1.v113605 ≤ Module.finrank ℚ L := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.v113605 := w575112 p.1.ι
  have hmax : p.1.v113605.IsMaximal := (w791498 (p.1.P : ℕ) p.1.ι).1
  have hdvd : Ideal.absNorm p.1.v113605 ∣ (p.1.P : ℕ) ^ Module.finrank ℚ L := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Module.finrank ℚ L := by
      rw [Ideal.absNorm_span_singleton]
      have : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
      simp [Int.natAbs_pow]
    rwa [h2] at h1
  obtain ⟨m, hm, w835561⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hf : w008867 L p.1.P p.1.v113605 = m := by
    unfold w008867; rw [w835561]; exact Nat.log_pow hPp.one_lt m
  have w713276 : Ideal.absNorm p.1.v113605 ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hmax.ne_top
  refine ⟨by rw [hf, w835561], ?_, by rw [hf]; exact hm⟩
  rw [hf]; rcases Nat.eq_zero_or_pos m with h0 | h0
  · exact absurd (by rw [w835561, h0, pow_zero]) w713276
  · exact h0

theorem w174603 {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c : ℝ} (hb : w358406 b c)
    (p : v921748 L) :
    ∃ (C : Type) (_ : Fintype C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Function.Injective (fun v => p.1.ι (ul v)) ∧
      (∀ a : 𝓞 L, ∃ v, p.1.ι (ul v) = p.1.ι a) ∧
      Fintype.card C = Ideal.absNorm p.1.v113605 ∧ 2 ≤ Fintype.card C ∧
      (∀ v, NumberField.house (ul v : L) ≤ c ^ 5 * (p.1.P : ℕ)) ∧
      ∀ v (n : ℤ), ul v = (n : 𝓞 L) → 0 ≤ n := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.v113605 := w575112 p.1.ι
  have hmax : p.1.v113605.IsMaximal := (w791498 (p.1.P : ℕ) p.1.ι).1
  have hbot : p.1.v113605 ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem; exact hPp.ne_zero (by exact_mod_cast hmem)
  obtain ⟨hN, -, hfd⟩ := w219854 p
  have hcard0 : Nat.card (𝓞 L ⧸ p.1.v113605) = Ideal.absNorm p.1.v113605 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 L ⧸ p.1.v113605) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard0]; exact (Ideal.absNorm_eq_zero_iff (I := p.1.v113605)).not.2 hbot
  letI : Fintype (𝓞 L ⧸ p.1.v113605) := Fintype.ofFinite _
  letI : Field (𝓞 L ⧸ p.1.v113605) := Ideal.Quotient.field p.1.v113605
  obtain ⟨rep, hrep, w279692⟩ := hb.v153612 hbot
  have w441061 : ∀ x y : 𝓞 L, p.1.ι x = p.1.ι y ↔
      Ideal.Quotient.mk p.1.v113605 x = Ideal.Quotient.mk p.1.v113605 y := by
    intro x y
    rw [Ideal.Quotient.eq, Pair.v113605, RingHom.mem_ker, map_sub, sub_eq_zero]
  let ul : 𝓞 L ⧸ p.1.v113605 → 𝓞 L := fun r =>
    if h : ∃ n : ℕ, n < (p.1.P : ℕ) ∧ Ideal.Quotient.mk p.1.v113605 (n : 𝓞 L) = r
    then ((Nat.find h : ℕ) : 𝓞 L) else rep r
  have hul : ∀ r, Ideal.Quotient.mk p.1.v113605 (ul r) = r := by
    intro r; simp only [ul]; split_ifs with h
    · exact (Nat.find_spec h).2
    · exact hrep r
  have hc1 : 1 ≤ c := hb.one_le
  have hc0 : 0 ≤ c := by linarith
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast hPp.one_lt.le
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have w372449 : 0 < Fintype.card D := by rw [hd]; exact Module.finrank_pos
  have w432456 : (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (p.1.P : ℕ) := by
    have h1 : (Ideal.absNorm p.1.v113605 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card D := by
      rw [hN, hd]; push_cast
      exact pow_le_pow_right₀ hP1 hfd
    calc (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ (((p.1.P : ℕ) : ℝ) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (p.1.P : ℕ) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) w372449.ne']
  have hint : ∀ (r : 𝓞 L ⧸ p.1.v113605) (z : ℤ), Ideal.Quotient.mk p.1.v113605 (z : 𝓞 L) = r →
      ∃ n : ℕ, n < (p.1.P : ℕ) ∧ Ideal.Quotient.mk p.1.v113605 (n : 𝓞 L) = r := by
    intro r z hz
    have hPz : (0 : ℤ) < ((p.1.P : ℕ) : ℤ) := by exact_mod_cast hPp.pos
    refine ⟨(z % ((p.1.P : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos z hPz
      have h0 := Int.emod_nonneg z hPz.ne'
      omega
    · rw [← hz, Ideal.Quotient.eq]
      have h0 := Int.emod_nonneg z hPz.ne'
      have hcast : (((z % ((p.1.P : ℕ) : ℤ)).toNat : ℕ) : 𝓞 L) = ((z % ((p.1.P : ℕ) : ℤ) : ℤ) : 𝓞 L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [hcast, ← Ideal.neg_mem_iff, neg_sub]
      have hsplit : (z : 𝓞 L) - ((z % ((p.1.P : ℕ) : ℤ) : ℤ) : 𝓞 L) =
          ((p.1.P : ℕ) : 𝓞 L) * ((z / ((p.1.P : ℕ) : ℤ) : ℤ) : 𝓞 L) := by
        have h := congrArg (Int.cast : ℤ → 𝓞 L) (Int.mul_ediv_add_emod z ((p.1.P : ℕ) : ℤ))
        push_cast at h
        linear_combination -h
      rw [hsplit]; exact Ideal.mul_mem_right _ _ hmem
  refine ⟨𝓞 L ⧸ p.1.v113605, inferInstance, 0, ul, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∃ n : ℕ, n < (p.1.P : ℕ) ∧ Ideal.Quotient.mk p.1.v113605 (n : 𝓞 L) = 0 :=
      ⟨0, hPp.pos, by simp⟩
    simp only [ul, dif_pos h]
    rw [(Nat.find_eq_zero h).2 ⟨hPp.pos, by simp⟩]; simp
  · intro r s hrs
    have := (w441061 _ _).1 hrs
    rwa [hul, hul] at this
  · intro a
    exact ⟨Ideal.Quotient.mk p.1.v113605 a, (w441061 _ _).2 (hul _)⟩
  · rw [← Nat.card_eq_fintype_card, hcard0]
  · exact Fintype.one_lt_card
  · intro r
    simp only [ul]; split_ifs with h
    · have hlt := (Nat.find_spec h).1
      have : ((((Nat.find h : ℕ) : 𝓞 L)) : L) = (((Nat.find h : ℕ) : ℤ) : L) := by simp
      rw [this, NumberField.house_intCast]
      have h5 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ hc1
      have : (((Nat.find h : ℕ) : ℤ) : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast hlt.le
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · calc NumberField.house (rep r : L) ≤ c ^ 2 * w154501 b (rep r) := hb.w007330 _
        _ ≤ c ^ 2 * (c * (p.1.P : ℕ)) := by
            gcongr
            exact (w279692 r).trans (mul_le_mul_of_nonneg_left w432456 hc0)
        _ = c ^ 3 * (p.1.P : ℕ) := by ring
        _ ≤ c ^ 5 * (p.1.P : ℕ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by norm_num)) (by positivity)
  · intro r n hn
    simp only [ul] at hn; split_ifs at hn with h
    · have : (((Nat.find h : ℕ) : ℤ)) = n := by exact_mod_cast hn
      omega
    · exact absurd (hint r n (by rw [← hn]; exact hrep r)) h

private theorem w433654 (p : v921748 L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.v113605 = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hmax : p.1.v113605.IsMaximal := (w791498 (p.1.P : ℕ) p.1.ι).1
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.v113605 := w575112 p.1.ι
  have hbot : p.1.v113605 ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem; exact p.1.P.2.ne_zero (by exact_mod_cast hmem)
  have hcard0 : Nat.card (𝓞 L ⧸ p.1.v113605) = Ideal.absNorm p.1.v113605 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 L ⧸ p.1.v113605) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard0]; exact (Ideal.absNorm_eq_zero_iff (I := p.1.v113605)).not.2 hbot
  letI : Fintype (𝓞 L ⧸ p.1.v113605) := Fintype.ofFinite _
  letI : Field (𝓞 L ⧸ p.1.v113605) := Ideal.Quotient.field p.1.v113605
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk p.1.v113605 a)
  rw [← Nat.card_eq_fintype_card, hcard0] at h1
  have h2 := congrArg (Ideal.Quotient.lift p.1.v113605 p.1.ι (fun x hx => hx)) h1
  erw [map_pow, Ideal.Quotient.lift_mk] at h2
  exact h2

theorem w345054 (p : v921748 L) {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) {C : Type} {ul : C → 𝓞 L}
    (hul : Function.Injective fun v => p.1.ι (ul v)) :
    Function.Injective fun v => p.1.ι (σ • ul v) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  intro v w hvw
  simp only [hσ] at hvw
  exact hul (frobenius_inj _ (p.1.P : ℕ) (by simpa [frobenius_def] using hvw))

theorem w120744 (p : v921748 L) {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) (a : 𝓞 L) :
    p.1.ι a = p.1.ι (σ • a) ^ ((p.1.P : ℕ) ^ (w008867 L p.1.P p.1.v113605 - 1)) := by
  obtain ⟨hN, hf1, -⟩ := w219854 p
  rw [hσ, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hf1, ← hN, w433654]

theorem w068122 (p : v921748 L) {σ : L ≃ₐ[ℚ] L}
    (hσ : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) :
    w008867 L p.1.P p.1.v113605 = 1 ↔ σ = 1 := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  obtain ⟨hN, hf1, -⟩ := w219854 p
  constructor
  · intro hf
    have hfix : ∀ a : 𝓞 L, p.1.ι a ^ (p.1.P : ℕ) = p.1.ι a := by
      intro a; have := w433654 p a; rwa [hN, hf, pow_one] at this
    obtain ⟨σ₀, -, huniq⟩ := w820320 (L := L) (p.1.P : ℕ) p.2 p.1.ι
    rw [huniq σ hσ, huniq 1 (fun x => by rw [one_smul, hfix])]
  · intro h1
    subst h1
    have hmax : p.1.v113605.IsMaximal := (w791498 (p.1.P : ℕ) p.1.ι).1
    have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.v113605 := w575112 p.1.ι
    have hbot : p.1.v113605 ≠ ⊥ := by
      intro h; rw [h, Ideal.mem_bot] at hmem; exact hPp.ne_zero (by exact_mod_cast hmem)
    have hcard0 : Nat.card (𝓞 L ⧸ p.1.v113605) = Ideal.absNorm p.1.v113605 := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hfin : Finite (𝓞 L ⧸ p.1.v113605) := by
      apply Nat.finite_of_card_ne_zero
      rw [hcard0]; exact (Ideal.absNorm_eq_zero_iff (I := p.1.v113605)).not.2 hbot
    letI : Fintype (𝓞 L ⧸ p.1.v113605) := Fintype.ofFinite _
    letI : Field (𝓞 L ⧸ p.1.v113605) := Ideal.Quotient.field p.1.v113605
    have w335024 : ∀ x : 𝓞 L ⧸ p.1.v113605, x ^ (p.1.P : ℕ) = x := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply RingHom.injective (Ideal.Quotient.lift p.1.v113605 p.1.ι (fun x hx => hx))
      erw [map_pow, Ideal.Quotient.lift_mk, ← hσ a, one_smul]
    have w713276 : (Polynomial.X ^ (p.1.P : ℕ) - Polynomial.X : Polynomial (𝓞 L ⧸ p.1.v113605)) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hPp.one_lt
    have hle : (Finset.univ : Finset (𝓞 L ⧸ p.1.v113605)).card ≤ (p.1.P : ℕ) := by
      have := Polynomial.card_le_degree_of_subset_roots
        (p := (Polynomial.X ^ (p.1.P : ℕ) - Polynomial.X : Polynomial (𝓞 L ⧸ p.1.v113605)))
        (Z := Finset.univ) (by
          intro x _
          rw [Polynomial.mem_roots w713276, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, w335024, sub_self])
      rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ hPp.one_lt] at this
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard0, hN] at hle
    by_contra hf
    have h2 : 2 ≤ w008867 L p.1.P p.1.v113605 := by omega
    have := Nat.pow_le_pow_right hPp.pos h2
    have hP2 := hPp.two_le
    nlinarith

theorem w274099 (h : v166225 L) {w809109 : ℝ} {m0 : ℕ} (hS : h.w846418 w809109 m0) (hm0 : 0 < m0)
    (hc : (m0 : ℝ) ≤ w809109) (p : v921748 L) (hP : w809109 < (p.1.P : ℕ)) :
    ∃ π : 𝓞 L, π ∈ p.1.v113605 ∧ NumberField.house (π : L) ≤ w809109 * (p.1.P : ℕ) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.span {π, ((p.1.P : ℕ) : 𝓞 L) ^ e} = p.1.v113605 := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPp : (p.1.P : ℕ).Prime := p.1.P.2
  have hmem : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.v113605 := w575112 p.1.ι
  have hbot : p.1.v113605 ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hmem; exact hPp.ne_zero (by exact_mod_cast hmem)
  obtain ⟨hN, -, hfd⟩ := w219854 p
  obtain ⟨π, hπ, 𝔪, w477261, hm, hφ⟩ := hS p.1.v113605 hbot
  have hd : Fintype.card h.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis h.b).symm
  have w372449 : 0 < Fintype.card h.D := by rw [hd]; exact Module.finrank_pos
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast hPp.one_lt.le
  have w432456 : (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ (p.1.P : ℕ) := by
    have h1 : (Ideal.absNorm p.1.v113605 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card h.D := by
      rw [hN, hd]; push_cast
      exact pow_le_pow_right₀ hP1 hfd
    calc (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)
        ≤ (((p.1.P : ℕ) : ℝ) ^ Fintype.card h.D) ^ ((1 : ℝ) / Fintype.card h.D) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (p.1.P : ℕ) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) w372449.ne']
  have hc0 : 0 ≤ w809109 := by
    have : (0 : ℝ) ≤ m0 := by positivity
    linarith
  refine ⟨π, hπ, ?_, ?_⟩
  · unfold NumberField.house
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    rw [NumberField.canonicalEmbedding.apply_at]
    exact (hφ φ).1.trans (mul_le_mul_of_nonneg_left w432456 hc0)
  · intro e he
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hπ
      · exact Ideal.pow_mem_of_mem _ hmem e (by omega)
    · have hcop : 𝔪 ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} = ⊤ := by
        have hnd : ¬ (p.1.P : ℕ) ∣ m0 := fun w672845 => by
          have h1 := Nat.le_of_dvd hm0 w672845
          have h2 : ((p.1.P : ℕ) : ℝ) ≤ m0 := by exact_mod_cast h1
          linarith
        have w734129 : Nat.Coprime m0 ((p.1.P : ℕ) ^ e) :=
          Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hPp).2 hnd))
        have hic : IsCoprime (m0 : ℤ) (((p.1.P : ℕ) ^ e : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 w734129
        have w541289 : IsCoprime (m0 : 𝓞 L) (((p.1.P : ℕ) : 𝓞 L) ^ e) := by
          have := hic.map (Int.castRingHom (𝓞 L)); simpa using this
        have hsup : Ideal.span {(m0 : 𝓞 L)} ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} = ⊤ :=
          Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff _ _).2 w541289)
        rw [eq_top_iff, ← hsup]; exact sup_le_sup_right hm _
      calc p.1.v113605 = p.1.v113605 * (𝔪 ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e}) := by
            rw [hcop, Ideal.mul_top]
        _ = p.1.v113605 * 𝔪 ⊔ p.1.v113605 * Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} := Ideal.mul_sup _ _ _
        _ ≤ Ideal.span {π} ⊔ Ideal.span {((p.1.P : ℕ) : 𝓞 L) ^ e} := by
            rw [w477261]; exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _
        _ = Ideal.span {π, ((p.1.P : ℕ) : 𝓞 L) ^ e} := by rw [Ideal.span_insert]

end w883580.Field.v690086.w993584
