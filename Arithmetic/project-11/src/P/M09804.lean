import P.M54084
section

noncomputable section
namespace w403962.w560503
open w439130
open _root_.NumberField w439130

theorem w440197 {F : Type} [Field F] [NumberField F] {ι : Type}
    (W : ι → 𝓞 F) (hW : ∀ g, W g ≠ 0) (x : 𝓞 F)
    (h : ∀ v : FinitePlace F, ∃ g, v (x : F) ≤ v (W g : F)) :
    x ∈ Ideal.span (Set.range W) := by
  by_contra hx
  have w513829 : (Ideal.span (Set.range W)).colon {x} ≠ ⊤ := by
    intro w513829
    apply hx
    have h1 : (1 : 𝓞 F) ∈ (Ideal.span (Set.range W)).colon {x} := w513829 ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨P, w044968, hJP⟩ := Ideal.exists_le_maximal _ w513829
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField w044968 (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, w044968.isPrime, hP0⟩
  obtain ⟨g, hg⟩ := h (FinitePlace.mk v)
  have hle : v.intValuation x ≤ v.intValuation (W g) := by
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_embedding_int,
          FinitePlace.norm_embedding_int,
      NNReal.coe_le_coe] at hg
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.mp hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuation (W g) = WithZero.exp (-(n : ℤ)) :=
    ⟨_, v.intValuation_if_neg (hW g)⟩
  have hdx : v.asIdeal ^ n ∣ Ideal.span {x} :=
    (v.intValuation_le_pow_iff_dvd x n).mp (hle.trans hn.le)
  have w163277 : v.asIdeal ^ n ∣ Ideal.span {W g} :=
    (v.intValuation_le_pow_iff_dvd (W g) n).mp hn.le
  have w960286 : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {W g} := by
    intro h'
    have h2 := (v.intValuation_le_pow_iff_dvd (W g) (n + 1)).mpr h'
    rw [hn, WithZero.exp_le_exp] at h2
    push_cast at h2
    omega
  obtain ⟨Q, hQ⟩ := w163277
  have hQP : ¬ Q ≤ P := by
    intro hQP
    apply w960286
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hQP)
  obtain ⟨r, w655215, w518737⟩ := SetLike.not_le_iff_exists.mp hQP
  apply w518737
  apply hJP
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdvd : Ideal.span {W g} ∣ Ideal.span {r * x} := by
    rw [hQ, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {r})]
    exact mul_dvd_mul hdx (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        w655215)))
  obtain ⟨c, hc⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rw [hc]
  exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨g, rfl⟩)

private theorem w614861 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (y : F) :
    0 ≤ w y := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_nonneg _

private theorem w863370 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) (w : InfinitePlace
    F) :
    w (a : F) ≤ Real.exp (v896959.w168457 a) := by
  unfold v896959.w168457
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

private theorem w694468 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp t) : v896959.w168457 a ≤ t := by
  have hh : house (a : F) ≤ Real.exp t := by
    unfold house
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  have h1 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  unfold v896959.w168457
  rw [← Real.log_exp t]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hh)

theorem w888756 (hR : w510443) (hN :
    w254997) : w510321 := by
  intro d F _ _ hd ι _ _ V x hV hx hloc
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast w110546
    linarith
  have hS1 : 1 ≤ w730594 F d := by
    unfold w730594 w087953
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have w463900 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
    have w306891 : (1 : ℝ) ≤ ((16 * (d + 1) ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 16 * (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have := mul_le_mul w306891 (show (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith) zero_le_one
      (by positivity)
    linarith
  have w045678 : ∀ a : 𝓞 F, 0 ≤ v896959.w168457 a := fun a => Real.log_nonneg (le_max_left _ _)
  have w493342 : 0 ≤ w439130.v023688 x := Real.log_nonneg (le_max_left _ _)
  obtain ⟨L, w842274⟩ : ∃ L : ℝ, L = ∑ g, v896959.w168457 (V g) := ⟨_, rfl⟩
  have w262360 : 0 ≤ L := w842274 ▸ Finset.sum_nonneg fun g _ => w045678 _
  obtain ⟨W, w591657⟩ : ∃ W : ι → 𝓞 F, ∀ g, W g = ∏ g' ∈ Finset.univ.erase g, V g' := ⟨_, fun _ =>
      rfl⟩
  have hW : ∀ g, W g ≠ 0 := fun g => by
    rw [w591657]
    exact Finset.prod_ne_zero_iff.mpr fun g' _ => hV g'
  have hVW : ∀ g, V g * W g = ∏ g', V g' := fun g => by
    rw [w591657]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ g)
  have w703229 : ∀ g (w : InfinitePlace F),
      w (W g : F) ≤ Real.exp (∑ g' ∈ Finset.univ.erase g, v896959.w168457 (V g')) := by
    intro g w
    rw [w591657, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun g' _ => w614861 _ _) fun g' _ => w863370 (V g') w
  obtain ⟨B, hB⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (w440197 W hW (x : 𝓞 F) fun v => by
      obtain ⟨g, hg⟩ := hloc v
      exact ⟨g, by rw [w591657]; exact hg⟩)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra w713276
    rw [not_nonempty_iff] at w713276
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hB
    exact hx (by exact_mod_cast hB.symm)
  have w418967 : ∀ g, ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
      w ((B g : F) - (θ : F) * (V g : F)) ≤ Real.exp (w730594 F d + v896959.w168457 (V g)) := by
    intro g
    obtain ⟨β, hβ⟩ := hR d F hd ((B g : F) / (V g : F))
    refine ⟨β, fun w => ?_⟩
    have w176635 : (V g : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hV g)
    have heq : (B g : F) - (β : F) * (V g : F) = (V g : F) * ((B g : F) / (V g : F) - (β : F)) := by
      field_simp <;> ring
    rw [heq, map_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (w863370 (V g) w) (hβ w) (w614861 _ _) (Real.exp_pos _).le
  choose θ hθ using w418967
  obtain ⟨A, w671926, w346887⟩ : ∃ A : ι → 𝓞 F,
      A g₀ = B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ ∧
      ∀ g, g ≠ g₀ → A g = B g - θ g * V g :=
    ⟨fun g => if g = g₀ then B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ else B g - θ g * V g,
      if_pos rfl, fun g hg => if_neg hg⟩
  have hsum : ∑ g, A g * W g = (x : 𝓞 F) := by
    rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
      ← Finset.add_sum_erase _ (fun g => B g * W g) (Finset.mem_univ g₀)]
    have h1 : ∑ g ∈ Finset.univ.erase g₀, A g * W g =
        ∑ g ∈ Finset.univ.erase g₀, (B g * W g - θ g * ∏ g', V g') :=
      Finset.sum_congr rfl fun g hg => by
        rw [w346887 g (Finset.ne_of_mem_erase hg), sub_mul, mul_assoc, hVW]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, w671926, add_mul, mul_assoc, hVW]
    ring
  have w817546 : ∀ g, g ≠ g₀ → ∀ w : InfinitePlace F,
      w (A g : F) ≤ Real.exp (w730594 F d + v896959.w168457 (V g)) := by
    intro g hg w
    rw [w346887 g hg]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using hθ g w
  have w371504 : ∀ w : InfinitePlace F, w (A g₀ : F) ≤ Real.exp (w439130.v023688 x + w730594 F d + L +
      (Fintype.card ι : ℝ) + ((d : ℝ) - 1) * L) := by
    intro w
    let ψ : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)
    have hψ : ∀ a : 𝓞 F, w (a : F) = ‖ψ a‖ := fun a => (InfinitePlace.norm_embedding_eq w _).symm
    have hsplit : A g₀ * W g₀ = (x : 𝓞 F) - ∑ g ∈ Finset.univ.erase g₀, A g * W g := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      ring
    have hnorm : ‖ψ (A g₀)‖ * ‖ψ (W g₀)‖ ≤
        Real.exp (w439130.v023688 x) + (Fintype.card ι : ℝ) * Real.exp (w730594 F d + L) := by
      rw [← norm_mul, ← map_mul, hsplit, map_sub, map_sum]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [map_intCast, Complex.norm_intCast]
        unfold w439130.v023688
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        exact le_max_right _ _
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (w730594 F d + L)) fun g hg => ?_).trans ?_
        · rw [map_mul, norm_mul, ← hψ, ← hψ]
          calc w (A g : F) * w (W g : F) ≤ Real.exp (w730594 F d + v896959.w168457 (V g)) *
                Real.exp (∑ g' ∈ Finset.univ.erase g, v896959.w168457 (V g')) :=
                mul_le_mul (w817546 g (Finset.ne_of_mem_erase hg) w) (w703229 g w) (w614861 _ _)
                  (Real.exp_pos _).le
            _ = Real.exp (w730594 F d + L) := by
                rw [← Real.exp_add, add_assoc,
                  Finset.add_sum_erase _ (fun g' => v896959.w168457 (V g')) (Finset.mem_univ g), w842274]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
              (Real.exp_pos _).le
    have w945242 : Real.exp (-(((d : ℝ) - 1) * L)) ≤ ‖ψ (W g₀)‖ := by
      have w980994 : v896959.w168457 (W g₀) ≤ L := by
        refine (w694468 (W g₀) (Finset.sum_nonneg fun g _ => w045678 _) (w703229
            g₀)).trans ?_
        rw [w842274]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun g _ _ => w045678 _
      have hpos : 0 < w (W g₀ : F) := InfinitePlace.pos_iff.mpr
          (RingOfIntegers.coe_ne_zero_iff.mpr (hW g₀))
      have h1 := (hN d F hd (W g₀)).2 (hW g₀) w
      rw [← hψ, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left w980994 hdm)) h1)
    have w139424 : Real.exp (w439130.v023688 x) + (Fintype.card ι : ℝ) * Real.exp (w730594 F d + L) ≤
        Real.exp (w439130.v023688 x + w730594 F d + L + (Fintype.card ι : ℝ)) := by
      have e1 : Real.exp (w439130.v023688 x) ≤ Real.exp (w439130.v023688 x + w730594 F d +
          L) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp (w730594 F d + L) ≤ Real.exp (w439130.v023688 x + w730594 F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have w694113 : 1 + (Fintype.card ι : ℝ) ≤ Real.exp (Fintype.card ι : ℝ) := by
        linarith [Real.add_one_le_exp (Fintype.card ι : ℝ)]
      calc Real.exp (w439130.v023688 x) + (Fintype.card ι : ℝ) * Real.exp (w730594 F d + L)
          ≤ Real.exp (w439130.v023688 x + w730594 F d + L) + (Fintype.card ι : ℝ) * Real.exp (w439130.v023688 x +
              w730594 F d + L) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
        _ = Real.exp (w439130.v023688 x + w730594 F d + L) * (1 + (Fintype.card ι : ℝ)) := by ring
        _ ≤ Real.exp (w439130.v023688 x + w730594 F d + L) * Real.exp (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left w694113 (Real.exp_pos _).le
        _ = Real.exp (w439130.v023688 x + w730594 F d + L + (Fintype.card ι : ℝ)) := by rw [← Real.exp_add]
    have key : ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) ≤
        Real.exp (w439130.v023688 x + w730594 F d + L + (Fintype.card ι : ℝ)) :=
      (mul_le_mul_of_nonneg_left w945242 (norm_nonneg _)).trans (hnorm.trans w139424)
    rw [hψ]
    calc ‖ψ (A g₀)‖ = ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) * Real.exp (((d : ℝ) - 1) *
           L) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (w439130.v023688 x + w730594 F d + L + (Fintype.card ι : ℝ)) * Real.exp (((d : ℝ) - 1) *
          L) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hn : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * w730594 F d :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hS1
  have w621878 : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  refine ⟨A, ?_, fun g => ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun g _ => by rw [w591657]
  · by_cases hg : g = g₀
    · rw [hg]
      refine (w694468 (A g₀) (by nlinarith) w371504).trans ?_
      rw [← w842274]
      nlinarith
    · refine (w694468 (A g) (by linarith [w045678 (V g)]) (w817546 g hg)).trans ?_
      have w403742 : v896959.w168457 (V g) ≤ L := w842274 ▸ Finset.single_le_sum (fun g' _ => w045678 (V
          g')) (Finset.mem_univ g)
      rw [← w842274]
      nlinarith

end w403962.w560503
