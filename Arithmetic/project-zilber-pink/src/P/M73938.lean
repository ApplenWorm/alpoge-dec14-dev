import P.M67895
import P.M28107

noncomputable section
namespace w439130.w906888.w827852
open NumberField Module w439130.w906888

variable {F : Type} [Field F] [NumberField F]

lemma w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

lemma w220405 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

lemma w505985 (y : F) :
    |((Algebra.trace ℚ F y : ℚ) : ℝ)| ≤ finrank ℚ F * house y := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := y)
  have h1 : |((Algebra.trace ℚ F y : ℚ) : ℝ)| =
      ‖algebraMap ℚ ℂ (Algebra.trace ℚ F y)‖ := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ y‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house y :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house y (σ : F →+* ℂ)
    _ = finrank ℚ F * house y := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

lemma w268413 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

lemma w486168 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : w824881 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨w514821, b', w637352, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, w637352] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have w430188 : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, w637352]
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have w557352 : house (b' i) ≤ 4 := by
      have := hb' i
      nlinarith [house_nonneg (b' i)]
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ := by
      rw [w430188]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := w505985 _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) =
        ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) :=
          mul_le_mul ((w268413 _).trans hq) (w514821 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _

lemma w364488 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : w824881 b G)
    (ρ M : 𝓞 F) (hM : M ≠ 0) (R : ℝ) (hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ R * w (M : F)) :
    ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * R + 1) ∧
      ∀ w : InfinitePlace F,
        w ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) ≤ 2 * finrank ℚ F * G * w (M : F) := by
  have hM' : (M : F) ≠ 0 := by exact_mod_cast hM
  have w777156 : ∀ w : InfinitePlace F, 0 < w (M : F) := fun w => w.pos_iff.mpr hM'
  have hq : house ((ρ : F) / M) ≤ R := w220405 fun w => by
    rw [map_div₀, div_le_iff₀ (w777156 w)]
    exact hR w
  obtain ⟨n, hn, hε⟩ := w486168 hG hb ((ρ : F) / M)
  refine ⟨n, fun i => (hn i).trans (by gcongr), fun w => ?_⟩
  have heq : ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) =
      (M : F) * ((ρ : F) / M - ∑ i, (n i : F) * (b i : F)) := by
    have hc : ∀ m : ℤ, ((m : 𝓞 F) : F) = (m : F) := fun m => by simp
    push_cast
    simp only [hc]
    field_simp
  rw [heq, map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((w881864 w _).trans hε) (w777156 w).le

lemma w372525 (D k : ℕ) (hk : k < 2 ^ D) :
    ∑ i : Fin D, (if k.testBit i then 2 ^ (i : ℕ) else 0) = k := by
  induction D generalizing k with
  | zero => simp at hk; simp [hk]
  | succ D ih =>
    rw [Fin.sum_univ_succ]
    have w053627 : k / 2 < 2 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hk; exact hk
    have h := ih (k / 2) w053627
    have hs : ∑ i : Fin D,
        (if k.testBit (i.succ : ℕ) then 2 ^ ((i.succ : Fin (D + 1)) : ℕ) else 0) =
        2 * ∑ i : Fin D, (if (k / 2).testBit i then 2 ^ (i : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.testBit_add_one, pow_succ]
      split_ifs <;> ring
    rw [hs, h]
    simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

omit [NumberField F] in
lemma w267939 {n : ℕ} (f : Fin n → 𝓞 F) (w : InfinitePlace F) (E : ℝ)
    (x : Fin n → ℝ) (hE : 0 ≤ E)
    (h : ∀ j, E * Real.exp (-x j) ≤ w (f j : F) ∧ w (f j : F) ≤ 4 * E * Real.exp (-x j)) :
    E ^ n * Real.exp (-∑ j, x j) ≤ w ((∏ j, f j : 𝓞 F) : F) ∧
      w ((∏ j, f j : 𝓞 F) : F) ≤ (4 * E) ^ n * Real.exp (-∑ j, x j) := by
  have hw : w ((∏ j, f j : 𝓞 F) : F) = ∏ j, w (f j : F) := by
    rw [show ((∏ j, f j : 𝓞 F) : F) = ∏ j, (f j : F) by push_cast; rfl]
    exact map_prod w.1 _ _
  have hl : E ^ n * Real.exp (-∑ j, x j) = ∏ j, (E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hu : (4 * E) ^ n * Real.exp (-∑ j, x j) = ∏ j, (4 * E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hw, hl, hu]
  constructor
  · gcongr with j
    · exact (h j).1
  · gcongr with j
    · exact (h j).2

lemma w239066 (a : 𝓞 F) (ha : a ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℚ (a : F) : ℚ) : ℝ)| := by
  rw [← Algebra.coe_norm_int]
  have h : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs h
  push_cast
  exact_mod_cast h1

lemma w000328 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    (∀ w : InfinitePlace F, 0 < w (a : F) ∧ 0 ≤ A - Real.log (w (a : F))) ∧
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) ≤ finrank ℚ F * A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  have hpos : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => InfinitePlace.pos_iff.mpr ha'
  refine ⟨fun w => ⟨hpos w, ?_⟩, ?_⟩
  · have h1 : w (a : F) ≤ Real.exp A := (w881864 w _).trans hA
    have h2 := Real.log_le_log (hpos w) h1
    rw [Real.log_exp] at h2
    linarith
  · have w463900 : Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (hpos w).ne')]
      simp [Real.log_pow]
    have w112245 : 0 ≤ Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) := by
      rw [InfinitePlace.prod_eq_abs_norm]
      exact Real.log_nonneg (by exact_mod_cast w239066 a ha)
    have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A -
          ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd, ← w463900]
    linarith

lemma v305056 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    ∃ z : 𝓞 F, ∀ w : InfinitePlace F, w640820 F * Real.exp A ≤ w ((a * z : 𝓞 F) : F) ∧
      w ((a * z : 𝓞 F) : F) ≤ 3 * w640820 F * Real.exp A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) with w414730
  have hI : I ≠ 0 := by
    rw [w414730, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun _ => Real.exp A) w ^ w.mult := by
    rw [w414730, FractionalIdeal.absNorm_span_singleton]
    have h := InfinitePlace.prod_eq_abs_norm (a : F)
    push_cast at h ⊢
    rw [← h]
    gcongr with w
    exact (w881864 w _).trans hA
  obtain ⟨u, hu, hb⟩ := w913053 F I (fun _ => Real.exp A) hI (fun _ => Real.exp_pos A) hnorm
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
  refine ⟨z, fun w => ?_⟩
  have hzu : ((a * z : 𝓞 F) : F) = u := by
    rw [← hz, Algebra.smul_def, mul_comm]
    push_cast
    rfl
  rw [hzu]
  exact hb w

lemma w911991 (A : ℝ) (x : InfinitePlace F → ℝ)
    (hx : ∑ w : InfinitePlace F, (w.mult : ℝ) * x w ≤ finrank ℚ F * A) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F, w640820 F * Real.exp (A - x w) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * w640820 F * Real.exp (A - x w) := by
  have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hnorm :
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun w => Real.exp (A - x w)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    push_cast
    apply Real.one_le_exp
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - x w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * x w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd]
    linarith
  obtain ⟨u, hu, hb⟩ := w913053 F 1 (fun w => Real.exp (A - x w)) one_ne_zero
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨y, fun w => ?_⟩
  have w003997 : ((y : 𝓞 F) : F) = u := hy
  rw [w003997]
  exact hb w

lemma w365932 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : w824881 b G)
    (M : ℕ → 𝓞 F) (hM : ∀ k, M k ≠ 0) (R H : ℝ)
    (w502249 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (y : 𝓞 F) (hy : ∀ w : InfinitePlace F, w (y : F) ≤ H * w (M 0 : F)) (K : ℕ) :
    ∃ (n : ℕ → Fin (finrank ℚ F) → ℤ) (ρ : 𝓞 F),
      y = ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i + ρ ∧
      (∀ w : InfinitePlace F, w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F)) ∧
      ∀ k i, |(n k i : ℝ)| ≤ 4 * finrank ℚ F * max H (2 * finrank ℚ F * G * R) + 1 := by
  have hd : (0 : ℝ) ≤ 4 * finrank ℚ F := by positivity
  induction K with
  | zero =>
    obtain ⟨n₀, hn₀, hρ⟩ := w364488 hG hb y (M 0) (hM 0) H hy
    refine ⟨fun _ => n₀, y - M 0 * ∑ i, (n₀ i : 𝓞 F) * b i, ?_, hρ, fun _ i => ?_⟩
    · simp
    · have := mul_le_mul_of_nonneg_left (le_max_left H (2 * finrank ℚ F * G * R)) hd
      linarith [hn₀ i]
  | succ K ih =>
    obtain ⟨n, ρ, hy', hρ, hn⟩ := ih
    have hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ (2 * finrank ℚ F * G * R) * w (M (K + 1) : F) := by
      intro w
      have h2 : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
      calc w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F) := hρ w
        _ ≤ 2 * finrank ℚ F * G * (R * w (M (K + 1) : F)) :=
          mul_le_mul_of_nonneg_left (w502249 K w) h2
        _ = _ := by ring
    obtain ⟨n', hn', w694965⟩ := w364488 hG hb ρ (M (K + 1)) (hM (K + 1)) _ hR
    refine ⟨fun k => if k = K + 1 then n' else n k,
      ρ - M (K + 1) * ∑ i, (n' i : 𝓞 F) * b i, ?_, w694965, fun k i => ?_⟩
    · beta_reduce
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hs : ∑ k ∈ Finset.range (K + 1),
          M k * ∑ i, ((if k = K + 1 then n' else n k) i : 𝓞 F) * b i =
          ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≠ K + 1 := by simp at hk; omega
        simp only [hk', ite_false]
      rw [hs]
      nth_rw 1 [hy']
      ring
    · by_cases hk : k = K + 1
      · simp only [hk, ite_true]
        have := mul_le_mul_of_nonneg_left (le_max_right H (2 * finrank ℚ F * G * R)) hd
        linarith [hn' i]
      · simp only [hk, ite_false]
        exact hn k i

end w439130.w906888.w827852
