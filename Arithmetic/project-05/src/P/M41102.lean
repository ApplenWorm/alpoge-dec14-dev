import P.M27288

namespace w595962

open Height Module Matrix

variable {L κ β σ : Type} [Field L] [NumberField L] [Fintype κ] {c : ℕ} {δ ω : κ → L}

theorem w418471 {ι : Type} [Fintype ι] (π : ι → ℚ) :
    ∃ (q : ℚ) (z : ι → ℤ), q ≠ 0 ∧ (∀ l, π l = q * z l) ∧ ∀ l, ((|z l| : ℤ) : ℝ) ≤ mulHeight π := by
  classical
  rcases eq_or_ne π 0 with rfl | h₀
  · exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 h₀
  have : Nonempty ι := ⟨l₀⟩
  obtain ⟨⟨b, hb⟩, hw⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) π
  choose w hw using hw
  have b₀ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb)
  obtain ⟨z, hz, hg⟩ := Finset.extract_gcd w (Finset.univ_nonempty (α := ι))
  have e (l : ι) : π l = ((Finset.univ.gcd w : ℤ) : ℚ) / b * z l := by
    have h₁ : (w l : ℚ) = b * π l := by simpa using hw l
    rw [div_mul_eq_mul_div, eq_div_iff b₀, ← Int.cast_mul, ← hz l (Finset.mem_univ l), h₁, mul_comm]
  have q₀ : ((Finset.univ.gcd w : ℤ) : ℚ) / b ≠ 0 := fun h => hl₀ (by rw [e, h, zero_mul]; rfl)
  refine ⟨_, z, q₀, e, fun l => ?_⟩
  have : π = (((Finset.univ.gcd w : ℤ) : ℚ) / b) • (((↑) : ℤ → ℚ) ∘ z) := funext e
  rw [this, mulHeight_smul_eq_mulHeight _ q₀, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg]
  exact_mod_cast Finite.le_ciSup (fun l => |z l|) l

theorem w106544 {ι : Type} [Fintype ι] {y : ι → L} (hi : ∀ l,
    IsIntegral ℤ (y l)) {R : ℝ}
    (r : 1 ≤ R) (s : ∀ (φ : L →+* ℂ) l, ‖φ (y l)‖ ≤ R) : mulHeight y ≤ R ^ finrank ℚ L := by
  rcases eq_or_ne y 0 with rfl | h₀
  · simpa using one_le_pow₀ r
  obtain ⟨l₀, -⟩ := Function.ne_iff.1 h₀
  have : Nonempty ι := ⟨l₀⟩
  rw [NumberField.mulHeight_eq h₀, ← NumberField.InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  have n₁ (v : NumberField.InfinitePlace L) : 0 ≤ ⨆ l, v (y l) :=
    Real.iSup_nonneg fun l => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (n₁ v) _) ?_).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (n₁ v) _) fun v _ => pow_le_pow_left₀ (n₁ v)
      (ciSup_le fun l => v.norm_embedding_eq (y l) ▸ s _ l) _)
  refine finprod_induction (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) ⟨zero_le_one, le_rfl⟩
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, (mul_le_of_le_one_right a.1 b.2).trans a.2⟩) (fun v =>
      ⟨?_, ciSup_le fun l => ?_⟩) |>.2
  · exact Real.iSup_nonneg fun l => apply_nonneg v _
  · exact v.norm_embedding_eq (y l) ▸
      NumberField.FinitePlace.norm_le_one L v.maximalIdeal (⟨y l,
        hi l⟩ : NumberField.RingOfIntegers L)

theorem w619564 [Fintype σ] [DecidableEq σ] {T : Matrix β σ ℂ} {F : Matrix (κ × β) σ ℂ}
    {γ : κ → ℂ}
    (e : ∀ b j, T b j = ∑ l, γ l * F (l, b) j) (I : σ → β) :
    w368697 T I = ∑ f : σ → κ, (∏ t, γ (f t)) * w368697 F fun t => (f t, I t) := by
  have e₁ : T.submatrix I id = fun t => ∑ l, γ l • F (l, I t) := by
    ext t j
    simp [e, Finset.sum_apply]
  have := (detRowAlternating (n := σ) (R := ℂ)).toMultilinearMap.map_sum fun t l => γ l • F (l, I t)
  rw [w368697, e₁]
  refine this.trans (Finset.sum_congr rfl fun f _ => ?_)
  exact (detRowAlternating (n := σ) (R := ℂ)).toMultilinearMap.map_smul_univ (fun t => γ (f t))
    fun t => F (f t, I t)

open Classical in
theorem w938754 (i : L →+* ℂ) (Z : (L ≃ₐ[ℚ] L) → Matrix β σ ℂ) (u : L ≃ₐ[ℚ] L)
    {γ : κ → ℂ}
    (hγ : ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if i.comp (u : L →+* L) = ψ then 1 else 0) (b : β)
      (j : σ) :
    Z u b j = ∑ l, γ l *
      (of fun (v : κ × β) j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * Z u v.2 j : Matrix (κ × β) σ ℂ) (l,
        b) j := by
  have e (w : L ≃ₐ[ℚ] L) : ∑ l, γ l * i (w (δ l)) = if u = w then 1 else 0 := by
    refine (hγ (i.comp (w : L →+* L))).trans (if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl)
    exact AlgEquiv.ext fun x => i.injective (RingHom.congr_fun h x)
  simp only [of_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e]
  simp

theorem w577365.w382258 [Fintype σ] [DecidableEq σ] (h : w577365 c δ ω)
    (i : L →+* ℂ)
    {Z : (L ≃ₐ[ℚ] L) → Matrix β σ ℂ} (ne : w368697 (Z 1) ≠ 0) :
    w368697 (of fun (v : κ × β) j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * Z u v.2 j) ≠ 0 := by
  refine fun e => ne (funext fun I => ?_)
  rw [w619564 (w938754 i Z 1 (h.sum_eq _)), e]
  simp

theorem w667823 [IsGalois ℚ L] (i φ : L →+* ℂ) :
    ∃ u : L ≃ₐ[ℚ] L, i.comp (u : L →+* L) = φ := by
  let := i.toAlgebra
  refine ⟨(φ.toRatAlgHom.restrictNormal' L), RingHom.ext fun x => ?_⟩
  exact φ.toRatAlgHom.restrictNormal_commutes L x

theorem w577365.w384406 [IsGalois ℚ L] [Fintype β] [Fintype σ] [DecidableEq σ]
    (h : w577365 c δ ω)
    (i : L →+* ℂ) (Z : (L ≃ₐ[ℚ] L) → Matrix β σ ℂ) {π : (σ → κ × β) →
      ℚ} (hπ : v760179 (algebraMap ℚ ℂ) π
      (w368697 (of fun (v : κ × β) j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * Z u v.2 j))) :
    ∃ y : (σ → β) → L, v760179 i y (w368697 (Z 1)) ∧
      logHeight y ≤ finrank ℚ L * (logHeight π + (Fintype.card σ * (Fintype.card κ * c) : ℕ)) := by
  classical
  obtain ⟨a, a₀, ha⟩ := hπ
  obtain ⟨q, z, q₀, hq, hz⟩ := w418471 π
  have b₀ : a * q ≠ 0 := mul_ne_zero a₀ (Rat.cast_ne_zero.2 q₀)
  have key (u : L ≃ₐ[ℚ] L) {γ : κ → ℂ}
      (hγ : ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if i.comp (u : L →+* L) = ψ then 1 else 0) (I : σ →
        β) :
      w368697 (Z u) I = a * q * ∑ f : σ → κ, (∏ t, γ (f t)) * z fun t => (f t, I t) := by
    rw [w619564 (w938754 i Z u hγ), ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Pi.smul_apply, Function.comp_apply, hq, smul_eq_mul, eq_ratCast, Rat.cast_mul,
      Rat.cast_intCast]
    ring
  let y (I : σ → β) : L := ∑ f : σ → κ, (∏ t, ω (f t)) * z fun t => (f t, I t)
  have val (u : L ≃ₐ[ℚ] L) (I : σ → β) : w368697 (Z u) I = a * q * i.comp (u : L →+* L) (y I) := by
    rw [key u (h.sum_eq _)]
    simp only [y, map_sum, map_mul, map_prod, map_intCast]
  refine ⟨y, ⟨a * q, b₀, funext fun I => val 1 I⟩, ?_⟩
  have r : 1 ≤ mulHeight π * Real.exp (Fintype.card σ * (Fintype.card κ * c) : ℕ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mulHeight π) (Real.one_le_exp (Nat.cast_nonneg _))
  have bound : mulHeight y ≤ (mulHeight π * Real.exp
    (Fintype.card σ * (Fintype.card κ * c) : ℕ)) ^ finrank ℚ L := by
    refine w106544 (fun I => IsIntegral.sum _ fun f _ =>
      (IsIntegral.prod _ fun t _ => h.integral _).mul (isIntegral_intCast _)) r fun φ I => ?_
    obtain ⟨u, rfl⟩ := w667823 i φ
    obtain ⟨γ, hγ, eγ⟩ := h.bounded (i.comp (u : L →+* L))
    rw [mul_left_cancel₀ b₀ ((val u I).symm.trans (key u eγ I))]
    have term (f : σ → κ) :
      ‖(∏ t, γ (f t)) * z fun t => (f t, I t)‖ ≤ (c : ℝ) ^ Fintype.card σ * mulHeight π := by
      rw [norm_mul, norm_prod, Complex.norm_intCast, ← Int.cast_abs]
      refine mul_le_mul ?_ (hz _) (by positivity) (by positivity)
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun t _ =>
        norm_nonneg (γ (f t))) fun t _ => hγ (f t)
    refine (norm_sum_le_of_le _ fun f _ => term f).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc, mul_comm,
      Nat.cast_pow,
      ← mul_pow, Nat.cast_mul, Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (mulHeight_pos π).le
    rw [Nat.cast_mul]
    linarith [Real.add_one_le_exp ((Fintype.card κ : ℝ) * c)]
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  refine (Real.log_le_log (mulHeight_pos y) bound).trans_eq ?_
  rw [Real.log_pow, Real.log_mul (mulHeight_pos π).ne' (Real.exp_pos _).ne', Real.log_exp]

end w595962

namespace w595962

open Height Module

variable {L κ β σ : Type} [Field L] [NumberField L] [Fintype κ] {c : ℕ} {δ ω : κ → L}

open NumberField
open scoped Pointwise

private theorem w561238 [IsGalois ℚ L] {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    ∏ s : L ≃ₐ[ℚ] L, s • I = Ideal.span {(Ideal.absNorm I : 𝓞 L)} := by
  have hle : Ideal.span {(Ideal.absNorm I : 𝓞 L)} ≤ ∏ s : L ≃ₐ[ℚ] L, s • I := by
    have e := Ideal.map_relNorm ℤ I (algebraMap ℤ (𝓞 L))
    rw [Ideal.relNorm_int, Ideal.map_span, Set.image_singleton, map_natCast] at e
    rw [e, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have e' : algebraMap ℤ (𝓞 L) (Algebra.intNorm ℤ (𝓞 L) x) = ∏ s : L ≃ₐ[ℚ] L, s • x := by
      apply RingOfIntegers.coe_injective
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ L,
        Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms, map_prod]
      rfl
    rw [Function.comp_apply, e']
    exact Ideal.prod_mem_prod fun s _ => Ideal.smul_mem_pointwise_smul s x I hx
  have hN : Ideal.absNorm (∏ s : L ≃ₐ[ℚ] L,
    s • I) = Ideal.absNorm (Ideal.span {(Ideal.absNorm I : 𝓞 L)}) := by
    have e : ∀ s : L ≃ₐ[ℚ] L, Ideal.absNorm (s • I) = Ideal.absNorm I := fun s => by
      rw [← Ideal.absNorm_relNorm ℤ, Ideal.relNorm_smul, Ideal.absNorm_relNorm]
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card]
    simp only [e, Finset.prod_const, Finset.card_univ]
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have h0 : Ideal.absNorm (∏ s : L ≃ₐ[ℚ] L, s • I) ≠ 0 := by
    rw [hN, Ideal.absNorm_span_natCast]
    exact pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 hI)
  rw [hC, map_mul, eq_comm, mul_eq_left₀ h0, Ideal.absNorm_eq_one_iff] at hN
  rw [hC, hN, Ideal.mul_top]

private theorem w659838 {ι : Type} [Fintype ι] {z : ι → ℤ} (hz : z ≠ 0) {B : ℝ}
    (hB : ∀ i, |(z i : ℝ)| ≤ B) : mulHeight (((↑) : ℤ → ℚ) ∘ z) ≤ B := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hz
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨y, hy, h1⟩ := Finset.extract_gcd z Finset.univ_nonempty
  set m := Finset.univ.gcd z
  have hm : m ≠ 0 := fun h => hi₀ (by rw [hy i₀ (Finset.mem_univ _), h, zero_mul]; rfl)
  have e : ((↑) : ℤ → ℚ) ∘ z = (m : ℚ) • (((↑) : ℤ → ℚ) ∘ y) :=
    funext fun i => by simp [hy i (Finset.mem_univ _)]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |y i|)
  rw [e, mulHeight_smul_eq_mulHeight _ (Int.cast_ne_zero.2 hm),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one h1, ← hi]
  refine le_trans ?_ (hB i)
  rw [hy i (Finset.mem_univ _), ← Int.cast_abs, Int.cast_le, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hm)

private theorem w520633 [IsGalois ℚ L] (φ : L →+* ℂ) (f : InfinitePlace L → ℝ) :
    ∏ s : L ≃ₐ[ℚ] L, f (.mk (φ.comp s)) = ∏ w, f w ^ w.mult := by
  classical
  have hb : Function.Bijective fun s : L ≃ₐ[ℚ] L => φ.comp (s : L →+* L) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun s t e => ?_, ?_⟩
    · exact AlgEquiv.ext fun x => φ.injective (DFunLike.congr_fun e x)
    · rw [Embeddings.card, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  rw [hb.prod_comp fun ψ => f (.mk ψ), ← Finset.prod_fiberwise' Finset.univ InfinitePlace.mk]
  simp only [Finset.prod_const, InfinitePlace.card_filter_mk_eq]

omit [Fintype κ] in
private theorem w205572 [IsGalois ℚ L] [Fintype β] (h : ∀ (φ : L →+* ℂ) j,
    ‖φ (δ j)‖ ≤ c) (p : β → L) (v) :
    |(w250290 δ p v : ℝ)| ≤ finrank ℚ L * c * ∏ w : InfinitePlace L,
      (⨆ b, w (p b)) ^ w.mult := by
  have e : |(w250290 δ p v : ℝ)| = ‖algebraMap ℚ ℂ (w250290 δ p v)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [e, w250290, trace_eq_sum_embeddings, ← AlgHom.card ℚ L ℂ, mul_assoc, ← nsmul_eq_mul,
    ← Finset.card_univ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun φ _ => ?_)
  rw [map_mul, map_prod, norm_mul, norm_prod, ← w520633 (φ : L →+* ℂ) fun w => ⨆ b, w (p b)]
  refine mul_le_mul (h φ _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) c.cast_nonneg
  exact Finite.le_ciSup_of_le (v.2 s) (le_of_eq rfl)

private theorem w577365.w889217 [IsGalois ℚ L] [Fintype β]
    (h : w577365 c δ ω)
    (x : β → 𝓞 L) :
      logHeight (w250290 δ fun b => x b) ≤ logHeight (fun b =>
      (x b : L)) + (finrank ℚ L * c : ℕ) := by
  classical
  by_cases hq : (w250290 δ fun b => (x b : L)) = 0
  · rw [hq, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hx : x ≠ 0 := by
    rintro rfl
    exact hq (funext fun v => by simp [w250290])
  have hx' : (fun b => (x b : L)) ≠ 0 :=
    fun e => hx (funext fun b => RingOfIntegers.coe_injective (congrFun e b))
  have hI : Ideal.span (Set.range x) ≠ ⊥ := fun e =>
    hx (funext fun b => Ideal.span_eq_bot.1 e _ (Set.mem_range_self b))
  have hfin := absNorm_mul_finprod_finitePlace_eq_one hx
  have w728137 := w561238 hI
  set N := Ideal.absNorm (Ideal.span (Set.range x))
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI)
  have hz : ∀ v, ∃ z : ℤ, w250290 δ (fun b => (x b : L)) v = N * z := fun v => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (w728137 ▸ Ideal.prod_mem_prod fun s _ =>
      Ideal.smul_mem_pointwise_smul s _ _ (Ideal.subset_span (Set.mem_range_self (v.2 s))))
    obtain ⟨z, hz⟩ := h.dual v.1 y y.isIntegral_coe
    have e : ∏ s : L ≃ₐ[ℚ] L, s (x (v.2 s) : L) = N * y := by
      have := congrArg (algebraMap (𝓞 L) L) hy
      rwa [map_prod, map_mul, map_natCast] at this
    exact ⟨z, by rw [w250290, e, mul_left_comm, ← nsmul_eq_mul, map_nsmul, hz, nsmul_eq_mul]⟩
  choose z hz using hz
  have e : (w250290 δ fun b => (x b : L)) = (N : ℚ) • (((↑) : ℤ → ℚ) ∘ z) := funext hz
  have hle : mulHeight (((↑) : ℤ → ℚ) ∘ z) ≤ (finrank ℚ L * c : ℕ) * mulHeight fun b =>
    (x b : L) := by
    refine w659838 (fun e' => hq (by rw [e, e']; ext; simp)) fun v => ?_
    have := w205572 h.norm_le (fun b => (x b : L)) v
    rw [hz, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, abs_mul, Nat.abs_cast] at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (Nat.cast_pos.2 hN)
    rw [NumberField.mulHeight_eq hx', Nat.cast_mul]
    linear_combination (-finrank ℚ L * c * ∏ w : InfinitePlace L, (⨆ b, w (x b)) ^ w.mult) * hfin
  have h0 : ((finrank ℚ L * c : ℕ) : ℝ) ≠ 0 := fun e' => by
    rw [e', zero_mul] at hle
    exact hle.not_gt (mulHeight_pos _)
  rw [e, logHeight_smul_eq_logHeight _ (Nat.cast_ne_zero.2 hN.ne'), add_comm]
  refine (Real.log_le_log (mulHeight_pos _) hle).trans ?_
  rw [Real.log_mul h0 (mulHeight_ne_zero _)]
  exact add_le_add (Real.log_le_self (Nat.cast_nonneg _)) le_rfl

theorem w577365.w047000 [IsGalois ℚ L] [Fintype β] (h : w577365 c δ ω)
    (p : β → L) :
    logHeight (w250290 δ p) ≤ logHeight p + (finrank ℚ L * c : ℕ) := by
  classical
  obtain ⟨n, hn, hp⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image p)
  have key := h.w889217 fun b =>
    ⟨n • p b, hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  have e1 : (fun b => n • p b) = (n : L) • p := funext fun b => zsmul_eq_mul _ _
  have e2 : w250290 δ ((n : L) • p) = ((n : ℚ) ^ Fintype.card (L ≃ₐ[ℚ] L)) • w250290 δ p :=
    funext fun v => by
    rw [Pi.smul_apply, w250290, w250290, ← map_smul]
    congr 1
    simp [Finset.prod_mul_distrib, mul_left_comm, Rat.smul_def]
  change logHeight (w250290 δ fun b => n • p b) ≤ logHeight (fun b => n • p b) + _ at key
  rwa [e1, e2, logHeight_smul_eq_logHeight _ (pow_ne_zero _ (Int.cast_ne_zero.2 hn)),
    logHeight_smul_eq_logHeight _ (Int.cast_ne_zero.2 hn)] at key

end w595962
