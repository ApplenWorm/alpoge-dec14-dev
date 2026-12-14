module
public import P.M00268
public import P.M15454

@[expose] public section

noncomputable section

namespace w439130.w611278

namespace w171150

open MvPolynomial NumberField Height Module

def v080867 (P B Z w859874 W₁ k l δ d Δ c : ℝ) : ℝ :=
  let w632472 := w859874 + B * W₁
  let w351293 := l + w632472 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + w351293) + Δ + 1) + B + 1
  (P + 1) + (w632472 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (w632472 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + w351293) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def w987286 (P B Z w859874 W₁ k l δ d Δ c : ℕ) : ℕ :=
  let w632472 := w859874 + B * W₁
  let w351293 := l + w632472 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + w351293) + Δ + 1) + B + 1
  (P + 1) + (w632472 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (w632472 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + w351293) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma w836842 (P B Z w859874 W₁ k l δ d Δ c : ℕ) :
    ((w987286 P B Z w859874 W₁ k l δ d Δ c : ℕ) : ℝ) = v080867 P B Z w859874 W₁ k l δ d Δ c := by
  simp only [w987286, v080867]
  push_cast
  ring

lemma w128541 {P B Z w859874 W₁ k l δ d Δ c P' B' Z' w082591 W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (w019127 : 0 ≤ Z) (w262360 : 0 ≤ w859874) (w547309 : 0 ≤ W₁) (w532320 : 0 ≤ k)
    (w308160 : 0 ≤ l) (w522544 : 0 ≤ δ) (w579870 : 0 ≤ d) (w647932 : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (w512847 : Z ≤ Z') (hL : w859874 ≤ w082591) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    v080867 P B Z w859874 W₁ k l δ d Δ c ≤ v080867 P' B' Z' w082591 W₁' k' l' δ' d' Δ' c' := by
  have w418994 : 0 ≤ P' := hP0.trans hP
  have w632791 : 0 ≤ B' := hB0.trans hB
  have w311743 : 0 ≤ Z' := w019127.trans w512847
  have w465517 : 0 ≤ w082591 := w262360.trans hL
  have w046760 : 0 ≤ W₁' := w547309.trans hW
  have w037248 : 0 ≤ k' := w532320.trans hk
  have w911238 : 0 ≤ l' := w308160.trans hl
  have w563792 : 0 ≤ δ' := w522544.trans hδ
  have w364810 : 0 ≤ d' := w579870.trans hd
  have w265143 : 0 ≤ Δ' := w647932.trans hΔ
  have w697155 : 0 ≤ c' := hc0.trans hc
  simp only [v080867]
  gcongr

lemma w797177 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma w404909 (𝒞 : Cone) {N : ℕ} (hs : 𝒞.w016848 N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, w467238, w101105, w287564, _, _, _, w556780, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (w556780 f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (w797177 (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (w556780 f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def w258527 (𝒞 : Cone) (P B Z w859874 w359147 d K : ℕ) : ℝ :=
  v080867 P B Z w859874 (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + w359147)) (Fintype.card 𝒞.Φ)

def bound (FP w920562 w851296 w326116 w406886 : ℕ → ℕ) (N : ℕ) : ℕ :=
  w987286 (FP N) (w920562 N) (w851296 N) (w326116 N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + w406886 N)) N

lemma w445730 {FP w920562 w851296 w326116 w406886 : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.w016848 N) (hd : d ≤ N) (hK : K ≤ N) :
    w258527 𝒞 (FP N) (w920562 N) (w851296 N) (w326116 N) (w406886 N) d K ≤ bound FP w920562 w851296 w326116 w406886 N := by
  have w217322 := w404909 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, w101105, w287564, _, w214069, w844260, w556780, _⟩ := hs
  have w713790 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => w214069 j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N w101105
    omega
  have w795580 : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (w556780 f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N w287564)
  have w463900 : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, w836842, w258527]
  refine w128541 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast w844260) w463900
    (by exact_mod_cast w795580) (by exact_mod_cast hd) ?_ (by exact_mod_cast w287564)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma w540278 {FP w920562 w851296 w326116 w406886 : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable w920562) (w512847 : Computable w851296) (hL : Computable w326116) (hD : Computable w406886) :
    Computable (bound FP w920562 w851296 w326116 w406886) := by
  have w081924 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have w462571 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP w920562 w851296 w326116 w406886 N
  simp only [bound, w987286]
  repeat' first
    | apply w081924 | apply hmul | apply w462571 | exact hP | exact hB | exact w512847 | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma w175166 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : w950109 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.w439252 C t y) :
    D.w439252 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, w758661, b₆, w993495⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (w993495 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, w264725⟩ := w758661 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (w264725 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, w264725⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (w264725 f).trans h₁⟩

lemma w108521 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma w531390 {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu w327192 : ℝ} (hB' : 0 ≤ B') (w837062 : B' < H')
    {N : ℕ} (w595136 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (w766263 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (w382363 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (w182151 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (w327192 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ w327192 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|w327192| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |w327192| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have w812651 : (N : L') ≠ 0 := by exact_mod_cast w595136.ne'
  have w751008 : (0 : ℝ) < N := by exact_mod_cast w595136
  have w587115 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp w751008]; exact hN2
  set G : L' := (N : L') / s' with hG
  have w736210 : G ≠ 0 := div_ne_zero w812651 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have w974735 : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := w766263 φ
    rw [hnorm, div_le_iff₀ w751008]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := w548854 (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have w800715 : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := w766263 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ w751008]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := w102531 (by linarith) h1
  obtain ⟨A, hA1, hA2, w427030⟩ := w182151 (fun f => u f / G) (B' + 1) (fun φ => by simpa using w800715 φ)
    (fun φ f => (w974735 φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (w911407 N w595136.ne').trans (mul_le_mul_of_nonneg_left w587115 hn)
  have w905690 : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine w103100 (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := w766263 φ
    exact w548854 (h2 f)
  have w252653 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (w905690 f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, w736210, ?_, fun φ => ⟨w800715 φ, w974735 φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : w327192 * (B' + 1 + 1) ≤ |w327192| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [w108521]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := w766263 φ₀
    have w479733 : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul w479733
    have w945427 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (w905690 f) (w382363 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN w945427
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [w108521]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => w252653 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have w966046 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ w327192 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := w427030 f
      _ ≤ |w327192| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) w966046
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

end w171150

end w439130.w611278
