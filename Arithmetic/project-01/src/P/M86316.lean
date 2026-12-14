import P.M29421
import P.M31320

namespace w595962

open Height Module NumberField

variable {K L κ β σ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Fintype κ] {c : ℕ}
  {δ ω : κ → L}

open scoped Pointwise

private theorem w276427 [IsGalois K L] {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    ∏ s : L ≃ₐ[K] L, s • I = (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L)) := by
  have hle : (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L)) ≤ ∏ s : L ≃ₐ[K] L, s • I := by
    rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have e : algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) x) = ∏ s : L ≃ₐ[K] L, s • x := by
      apply RingOfIntegers.coe_injective
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L,
        Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms, map_prod]
      rfl
    rw [Function.comp_apply, e]
    exact Ideal.prod_mem_prod fun s _ => Ideal.smul_mem_pointwise_smul s x I hx
  have hN : Ideal.absNorm (∏ s : L ≃ₐ[K] L, s • I) = Ideal.absNorm I ^ finrank K L := by
    have e : ∀ s : L ≃ₐ[K] L, Ideal.absNorm (s • I) = Ideal.absNorm I := fun s => by
      rw [← Ideal.absNorm_relNorm ℤ, Ideal.relNorm_smul, Ideal.absNorm_relNorm]
    rw [map_prod, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    simp only [e, Finset.prod_const, Finset.card_univ]
  have h0 := hN.trans_ne (pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 hI))
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have e := congrArg Ideal.absNorm hC
  rw [Ideal.absNorm_algebraMap, Ideal.absNorm_relNorm, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, ← hN,
    map_mul, eq_comm, mul_eq_left₀ h0, Ideal.absNorm_eq_one_iff] at e
  rw [hC, e, Ideal.mul_top]

omit [Fintype κ] in
private theorem w967136 {d : L} (h : ∀ y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (d * y) = z)
    {J : Ideal (𝓞 K)} {y : 𝓞 L} (hy : y ∈ J.map (algebraMap (𝓞 K) (𝓞 L))) (w : 𝓞 L) :
    ∃ z ∈ J, (z : K) = discr K * Algebra.trace K L (d * (w * y : 𝓞 L)) := by
  induction hy using Submodule.span_induction generalizing w with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    have i := isIntegral_discr_mul_of_mem_traceDual (A := ℤ) (1 : Submodule (𝓞 K) K) (b := integralBasis K)
      (fun i => by rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _) (a := 1)
      (Submodule.one_le.1 le_rfl) (x := Algebra.trace K L (d * w)) (Submodule.mem_traceDual.2 fun a ha => by
        obtain ⟨u, rfl⟩ := Submodule.mem_one.1 ha
        obtain ⟨z, hz⟩ := h (algebraMap (𝓞 K) (𝓞 L) u * w : 𝓞 L) (RingOfIntegers.isIntegral_coe _)
        refine ⟨z, hz.symm.trans ?_⟩
        rw [Algebra.traceForm_apply, mul_comm _ (algebraMap _ K u), ← smul_eq_mul (algebraMap _ K u), ← map_smul,
          Algebra.trace_trace, Algebra.smul_def, mul_left_comm]
        rfl)
    rw [← coe_discr, Rat.smul_one_eq_cast, Rat.cast_intCast] at i
    refine ⟨⟨_, i⟩ * j, J.mul_mem_left _ hj, ?_⟩
    have e : d * (w * algebraMap (𝓞 K) (𝓞 L) j : 𝓞 L) = (j : K) • (d * w) := by
      rw [Algebra.smul_def, mul_comm (algebraMap K L _), mul_assoc]
      rfl
    rw [e, map_smul, smul_eq_mul, mul_comm (j : K), ← mul_assoc]
    rfl
  | zero => exact ⟨0, J.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, e⟩ := hx w
    obtain ⟨v, w573381, e'⟩ := hy w
    exact ⟨u + v, J.add_mem hu w573381, by simp only [map_add, mul_add, e, e']⟩
  | smul a x _ hx => simpa only [smul_eq_mul, mul_assoc] using hx (w * a)

private theorem w695632 [IsGalois K L] (f : (L →+* ℂ) → ℝ) :
    ∏ φ : K →+* ℂ, ∏ s : L ≃ₐ[K] L, f ((ComplexEmbedding.lift L φ).comp s) = ∏ ψ, f ψ := by
  have hb : Function.Bijective fun q : (K →+* ℂ) × (L ≃ₐ[K] L) =>
      (ComplexEmbedding.lift L q.1).comp (q.2 : L →+* L) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨φ, s⟩ ⟨ψ, t⟩ e
      obtain rfl : φ = ψ := RingHom.ext fun x => by simpa using DFunLike.congr_fun e (algebraMap K L x)
      exact congrArg _ (AlgEquiv.ext fun x => (ComplexEmbedding.lift L φ).injective (DFunLike.congr_fun e x))
    · rw [Fintype.card_prod, Embeddings.card, Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, finrank_mul_finrank]
  rw [← hb.prod_comp f, Fintype.prod_prod_type]

omit [Fintype κ] in
private theorem w571142 [IsGalois K L] [Fintype β] (h : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c) (p : β → L)
    (φ : K →+* ℂ) (v) : ‖φ (w902920 K δ p v)‖ ≤
      finrank K L * (c * ∏ s : L ≃ₐ[K] L, ⨆ b, ‖(ComplexEmbedding.lift L φ).comp s (p b)‖) := by
  rw [← ComplexEmbedding.lift_algebraMap_apply L φ, w902920, trace_eq_sum_automorphisms, map_sum,
    ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_)
  rw [map_mul, map_mul, map_prod, map_prod, norm_mul, norm_prod, ← Equiv.prod_comp (Equiv.mulLeft u)
    fun s : L ≃ₐ[K] L => ⨆ b, ‖(ComplexEmbedding.lift L φ).comp s (p b)‖]
  refine mul_le_mul (h ((ComplexEmbedding.lift L φ).comp u) _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun s _ => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _) c.cast_nonneg
  exact Finite.le_ciSup_of_le (v.2 s) (le_of_eq rfl)

private theorem w577365.w889217 [IsGalois K L] [Fintype β] (h : w577365 c δ ω)
    (x : β → 𝓞 L) : logHeight (w902920 K δ fun b => x b) ≤
      logHeight (fun b => (x b : L)) + finrank ℚ K * (Real.log |(discr K : ℝ)| + (finrank ℚ L * c : ℕ)) := by
  classical
  have D₁ : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  by_cases hq : (w902920 K δ fun b => (x b : L)) = 0
  · have := Real.log_nonneg D₁
    rw [hq, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have : Nonempty (κ × ((L ≃ₐ[K] L) → β)) := (Function.ne_iff.1 hq).nonempty
  have hx : x ≠ 0 := by
    rintro rfl
    exact hq (funext fun v => by simp [w902920])
  have hI : Ideal.span (Set.range x) ≠ ⊥ := fun e =>
    hx (funext fun b => Ideal.span_eq_bot.1 e _ (Set.mem_range_self b))
  choose z hz hz' using fun v : κ × ((L ≃ₐ[K] L) → β) => w967136 (h.dual v.1)
    (w276427 (K := K) hI ▸ Ideal.prod_mem_prod fun s _ =>
      Ideal.smul_mem_pointwise_smul s _ _ (Ideal.subset_span (Set.mem_range_self (v.2 s)))) 1
  have D₀ : (discr K : K) ≠ 0 := Int.cast_ne_zero.2 (discr_ne_zero K)
  have e : (fun v => (z v : K)) = (discr K : K) • w902920 K δ fun b => (x b : L) := funext fun v => by
    rw [hz', one_mul, RingOfIntegers.coe_eq_algebraMap, map_prod]
    rfl
  have z₀ : z ≠ 0 := fun k => smul_ne_zero D₀ hq (by rw [← e, k]; rfl)
  have h₁ := w823596.w384056.w469031 z₀
  have h₂ := w823596.w384056.w469031 hx
  have hN : Ideal.absNorm (Ideal.span (Set.range x)) ≤ Ideal.absNorm (Ideal.span (Set.range z)) := by
    rw [← Ideal.absNorm_relNorm (𝓞 K)]
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 fun k => z₀ (funext fun v =>
      Ideal.span_eq_bot.1 k _ (Set.mem_range_self v)))) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.2 ?_))
    rintro _ ⟨v, rfl⟩
    exact hz v
  have h₃ : ∏ φ : K →+* ℂ, ⨆ v, ‖φ (z v)‖ ≤
      (|(discr K : ℝ)| * (finrank ℚ L * c : ℕ)) ^ finrank ℚ K * ∏ ψ : L →+* ℂ, ⨆ b, ‖ψ (x b)‖ := by
    rw [← w695632 (K := K) (L := L), ← Embeddings.card K ℂ, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun φ _ => Real.iSup_nonneg fun _ => norm_nonneg _) fun φ _ => ciSup_le fun v => ?_
    rw [congrFun e v, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, map_intCast, Complex.norm_intCast, mul_assoc,
      Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((w571142 h.norm_le _ φ v).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg c.cast_nonneg (Finset.prod_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _))))
      (abs_nonneg _)
    exact Nat.cast_le.2 (finrank_mul_finrank ℚ K L ▸ Nat.le_mul_of_pos_left _ finrank_pos)
  have hle : mulHeight (fun v => (z v : K)) ≤
      (|(discr K : ℝ)| * (finrank ℚ L * c : ℕ)) ^ finrank ℚ K * mulHeight fun b => (x b : L) := by
    rw [← h₁, ← h₂, ← mul_assoc] at h₃
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 hN) (mulHeight_pos _).le).trans h₃)
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI)))
  have h0 : ((finrank ℚ L * c : ℕ) : ℝ) ≠ 0 := fun k => by
    rw [k, mul_zero, zero_pow finrank_pos.ne', zero_mul] at hle
    exact hle.not_gt (mulHeight_pos _)
  rw [← logHeight_smul_eq_logHeight _ D₀, ← e, add_comm]
  refine (Real.log_le_log (mulHeight_pos _) hle).trans ?_
  rw [Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow, Real.log_mul (by positivity) h0]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_self (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)) le_rfl

theorem w577365.w137477 [IsGalois K L] [Fintype β] (h : w577365 c δ ω) (p : β → L) :
    logHeight (w902920 K δ p) ≤
      logHeight p + finrank ℚ K * (Real.log |(discr K : ℝ)| + (finrank ℚ L * c : ℕ)) := by
  classical
  obtain ⟨n, hn, hp⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image p)
  have key := h.w889217 (K := K) fun b =>
    ⟨n • p b, hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  have e₁ : (fun b => n • p b) = (n : L) • p := funext fun b => zsmul_eq_mul _ _
  have e₂ : w902920 K δ ((n : L) • p) = ((n : K) ^ Fintype.card (L ≃ₐ[K] L)) • w902920 K δ p :=
    funext fun v => by
      rw [Pi.smul_apply, w902920, w902920, ← map_smul]
      congr 1
      simp [Finset.prod_mul_distrib, mul_left_comm, Algebra.smul_def]
  change logHeight (w902920 K δ fun b => n • p b) ≤ logHeight (fun b => n • p b) + _ at key
  rwa [e₁, e₂, logHeight_smul_eq_logHeight _ (pow_ne_zero _ (Int.cast_ne_zero.2 hn)),
    logHeight_smul_eq_logHeight _ (Int.cast_ne_zero.2 hn)] at key

end w595962
