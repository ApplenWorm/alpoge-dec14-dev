module
public import P.M73945
public import P.M72742
public import P.M11029
public import P.M47446

@[expose] public section

namespace w387988

open PeriodPair

private lemma w275588 (p : ℕ) (hp : p.Prime) (e : ℤ) (τ₀ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (w827820 : τ₀.im ≠ 0) (β u v : ℤ)
    (hN : u ^ 2 - e * u * v + v ^ 2 = p) (h₁ : (p : ℤ) ∣ u - β * v)
    (h₂ : (p : ℤ) ∣ v + (u - e * v) * β) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      w295793 a' b' c' d' ((τ₀ + β) / p) = τ₀ := by
  obtain ⟨d', hd⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w357838 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w573381 : v ≠ 0 := by
    rintro rfl
    have hu : u ^ 2 = (p : ℤ) := by linear_combination hN
    have h2 : u.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs hu
      simpa [Int.natAbs_pow] using this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by rw [← h2]; ring⟩
    have w558977 := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at h2
      nlinarith
  refine ⟨u - e * v, -q, v, d', ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination -(u - e * v) * hd - v * hq + hN
  · unfold w295793
    generalize w119154 : (τ₀ + β) / (p : ℂ) = τ'
    have hτ' : (p : ℂ) * τ' = τ₀ + β := by
      rw [← w119154]
      field_simp
    have w385885 : (u : ℂ) - β * v = p * d' := by exact_mod_cast hd
    have w075690 : (v : ℂ) + (u - e * v) * β = p * q := by exact_mod_cast hq
    have hden : (v : ℂ) * τ' + d' ≠ 0 := by
      intro h0
      have h1 : (v : ℂ) * (τ₀ + β) + p * d' = 0 := by
        linear_combination (p : ℂ) * h0 - (v : ℂ) * hτ'
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        add_zero, Complex.add_re, zero_mul, Complex.natCast_re, mul_zero, Complex.natCast_im,
        Complex.zero_im, mul_eq_zero, Int.cast_eq_zero] at this
      rcases this with h | h
      · exact w573381 (by exact_mod_cast h)
      · exact w827820 h
    push_cast
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ w357838
    linear_combination (u - e * v - τ₀ * v) * hτ' + w075690 + τ₀ * w385885 - v * hτ

private lemma w369534 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (P Q : ℤ)
    (h : ((P : ℂ) * L.ω₁ + Q * L.ω₂) / p ∈ L.lattice) :
    (P : ZMod p) = 0 ∧ (Q : ZMod p) = 0 := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  have w357838 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff w357838] at hmn
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep ((p * m - P : ℤ) : ℝ)
    ((p * n - Q : ℤ) : ℝ) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination hmn)
  have w860464 : (p : ℤ) * m - P = 0 := by exact_mod_cast h1
  have h2' : (p : ℤ) * n - Q = 0 := by exact_mod_cast h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, by linarith⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨n, by linarith⟩⟩

private lemma w464211 (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    τ₀ * (A * ω₁ + B * ω₂) = ((B - e * A : ℤ) : ℂ) * ω₁ + ((-A : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (A * ω₂) * hτ

private lemma w220766 (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    (-e - τ₀) * (A * ω₁ + B * ω₂) = ((-B : ℤ) : ℂ) * ω₁ + ((A - e * B : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (-A * ω₂) * hτ

private lemma w953135 {e : ℤ} {τ₀ θ : ℂ} (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0)
    (hθ : θ ^ 2 + e * θ + 1 = 0) : θ = τ₀ ∨ θ = -e - τ₀ := by
  have : (θ - τ₀) * (θ - (-e - τ₀)) = 0 := by linear_combination hθ - hτ
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma w614254 (L : PeriodPair) (e : ℤ) {τ₀ ζ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hζ : ζ = τ₀ ∨ ζ = -e - τ₀) {v : ℂ}
    (w573381 : v ∈ L.lattice) : ζ * v ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp w573381
  rcases hζ with rfl | rfl
  · rw [w464211 e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩
  · rw [w220766 e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩

private lemma w431418 {e : ℤ} {τ₀ θ : ℂ} (w103763 : θ = τ₀ ∨ θ = -e - τ₀) :
    -e - θ = τ₀ ∨ -e - θ = -e - τ₀ := by
  rcases w103763 with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by ring)

private lemma w095097 (L : PeriodPair) (e : ℤ) {τ₀ θ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = θ * v := by
  have w103763 := w953135 hτ hθ
  constructor
  · intro hw
    refine ⟨(-e - θ) * w, w614254 L e hω hτ (w431418 w103763) hw, ?_⟩
    linear_combination w * hθ
  · rintro ⟨v, w573381, rfl⟩
    exact w614254 L e hω hτ w103763 w573381

private lemma w945059 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (θ : ℂ) (A B A' B' X Y : ℤ)
    (hX : θ * (A * L.ω₁ + B * L.ω₂) = X * L.ω₁ + Y * L.ω₂)
    (h : (A' * L.ω₁ + B' * L.ω₂) / p - θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice ∨
      (A' * L.ω₁ + B' * L.ω₂) / p + θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice) :
    ∃ s : ZMod p, s ^ 2 = 1 ∧ (A' : ZMod p) = s * X ∧ (B' : ZMod p) = s * Y := by
  rw [← mul_div_assoc, hX] at h
  rcases h with h | h
  · have h' : (((A' - X : ℤ) : ℂ) * L.ω₁ + ((B' - Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := w369534 L hp _ _ h'
    push_cast at h1 h2
    exact ⟨1, one_pow _, by linear_combination h1, by linear_combination h2⟩
  · have h' : (((A' + X : ℤ) : ℂ) * L.ω₁ + ((B' + Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := w369534 L hp _ _ h'
    push_cast at h1 h2
    exact ⟨-1, by ring, by linear_combination h1, by linear_combination h2⟩

private lemma w720191 (L : PeriodPair) (p : ℕ) [Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hω : L.ω₁ = τ₀ * L.ω₂) (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0)
    (l : ℕ) (hl : (l : ZMod p) ≠ 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (w022294 : L.weierstrassP (w734033 L p (l • a₀)) =
      L.weierstrassP (θ * w734033 L p a₀)) :
    a₀ 0 ≠ 0 ∧ (a₀ 1 / a₀ 0) ^ 2 - e * (a₀ 1 / a₀ 0) + 1 = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have w157548 : ∀ c : Fin 2 → ZMod p, w734033 L p c =
      ((((c 0).val : ℤ) : ℂ) * L.ω₁ + (((c 1).val : ℤ) : ℂ) * L.ω₂) / p := by
    intro c
    simp [w734033]
  have hcast : ∀ u : ZMod p, (((u.val : ℤ)) : ZMod p) = u := by
    intro u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have w387345 : ∀ i, (l • a₀) i = (l : ZMod p) * a₀ i := by
    intro i
    simp [nsmul_eq_mul]
  have hnot : ∀ c : Fin 2 → ZMod p, c ≠ 0 → w734033 L p c ∉ L.lattice := by
    intro c hc hmem
    rw [w157548] at hmem
    obtain ⟨h1, h2⟩ := w369534 L hp0 _ _ hmem
    rw [hcast] at h1 h2
    exact hc (funext fun i ↦ by fin_cases i <;> simp [h1, h2])
  have hla : l • a₀ ≠ 0 := by
    intro h
    apply ha₀
    funext i
    have := congrFun h i
    rw [w387345] at this
    simpa [hl] using this
  have w103763 := w953135 hτ hθ
  have w875500 : θ * w734033 L p a₀ ∉ L.lattice := by
    intro hmem
    apply hnot a₀ ha₀
    have := w614254 L e hω hτ (w431418 w103763) hmem
    have hinv : (-(e : ℂ) - θ) * θ = 1 := by linear_combination -hθ
    rwa [← mul_assoc, hinv, one_mul] at this
  have w423081 := (w532041 L).2 _ (hnot _ hla) _ w875500 w022294
  rw [w157548, w157548] at w423081
  have hQ : a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2 = 0 := by
    rcases w103763 with rfl | rfl
    · obtain ⟨s, hs, h1, h2⟩ := w945059 L hp0 _ _ _ _ _ _ _ (w464211 e hω hτ _ _) w423081
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, w387345] at h1 h2
      linear_combination (-s * a₀ 1) * h1 + (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
    · obtain ⟨s, hs, h1, h2⟩ := w945059 L hp0 _ _ _ _ _ _ _ (w220766 e hω hτ _ _) w423081
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, w387345] at h1 h2
      linear_combination (s * a₀ 1) * h1 - (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
  have hx : a₀ 0 ≠ 0 := by
    intro hx0
    have hy : a₀ 1 = 0 := by
      rw [hx0] at hQ
      simpa using hQ
    apply ha₀
    funext i
    fin_cases i <;> simp [hx0, hy]
  refine ⟨hx, ?_⟩
  generalize hb : a₀ 1 / a₀ 0 = β
  have hy : a₀ 1 = β * a₀ 0 := by rw [← hb, div_mul_cancel₀ _ hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination hQ - (a₀ 1 + β * a₀ 0 - e * a₀ 0) * hy

private lemma w049604 (p : ℕ) [hp : Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (w827820 : τ₀.im ≠ 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (a b : ℤ)
    (l : ℕ) (hN : a ^ 2 - e * a * b + b ^ 2 = p) (hl : (p : ℤ) ∣ (l : ℤ) ^ 2 + e * l + 1)
    (hab : (p : ℤ) ∣ a + b * l) (L : PeriodPair) (hω : L.ω₁ = τ₀ * L.ω₂)
    {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (w022294 : L.weierstrassP (w734033 L p (l • a₀)) =
      L.weierstrassP (θ * w734033 L p a₀)) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      w295793 a' b' c' d' (w295793 (w371362 p (w484621 a₀))
        (w488632 p (w484621 a₀)) 0 (w257589 p (w484621 a₀)) τ₀) = τ₀ := by
  have w475613 : (l : ZMod p) ^ 2 + e * l + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hl
    push_cast at this
    exact this
  have w493721 : (a : ZMod p) + b * l = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    push_cast at this
    exact this
  have w308160 : (l : ZMod p) ≠ 0 := by
    intro h
    rw [h] at w475613
    simp at w475613
  obtain ⟨hx, hβ⟩ := w720191 L p e τ₀ θ hω hτ hθ l w308160 ha₀ w022294
  have hidx : w484621 a₀ = (a₀ 1 / a₀ 0).val := by simp [w484621, hx]
  have hlt : w484621 a₀ < p := hidx ▸ ZMod.val_lt _
  have w114136 : w295793 (w371362 p (w484621 a₀)) (w488632 p (w484621 a₀)) 0
      (w257589 p (w484621 a₀)) τ₀ = (τ₀ + ((w484621 a₀ : ℤ) : ℂ)) / (p : ℂ) := by
    simp [w295793, w371362, w488632, w257589, hlt]
  rw [w114136]
  have w997328 : ((w484621 a₀ : ℕ) : ZMod p) = a₀ 1 / a₀ 0 := by
    rw [hidx]
    exact ZMod.natCast_zmod_val _
  generalize a₀ 1 / a₀ 0 = β at hβ w997328
  have hfac : (β + l) * (β - e - l) = 0 := by linear_combination hβ - w475613
  rcases mul_eq_zero.mp hfac with hc | hc
  · refine w275588 p hp.out e τ₀ hτ w827820 _ a b hN ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [w997328]
      linear_combination w493721 - b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [w997328]
      linear_combination b * hβ + β * (w493721 - b * hc)
  · refine w275588 p hp.out e τ₀ hτ w827820 _ (a - e * b) (-b)
      (by linear_combination hN) ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [w997328]
      linear_combination w493721 + b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [w997328]
      linear_combination β * w493721 - b * w475613 - b * l * hc

private lemma w454028 (ρ : ℂ) (hρ : ρ = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    ρ ^ 2 + (1 : ℤ) * ρ + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [hρ]
  push_cast
  linear_combination h

private lemma w314520 {e : ℤ} (he : e = 0 ∨ e = 1) {τ₀ : ℂ}
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) : τ₀.im ≠ 0 := by
  intro w588651
  have w795422 := congrArg Complex.re hτ
  simp [pow_two, w588651] at w795422
  rcases he with rfl | rfl
  · simp at w795422
    nlinarith [sq_nonneg τ₀.re]
  · simp at w795422
    nlinarith [sq_nonneg (τ₀.re + 1 / 2)]

theorem w887942 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (l : ℕ) (θ : ℂ) (hab : w036597 p j₀ a b l θ) {μ₀ : ℂ}
    (L : PeriodPair) (hL₁ : L.ω₁ = 2 * Real.pi / μ₀ * w358608 j₀)
    (hL₂ : L.ω₂ = 2 * Real.pi / μ₀) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (w022294 : L.weierstrassP (w734033 L p (l • a₀)) =
      w551388 j₀ θ (L.weierstrassP (w734033 L p a₀))) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      w295793 a' b' c' d' (w295793 (w371362 p (w484621 a₀))
        (w488632 p (w484621 a₀)) 0 (w257589 p (w484621 a₀)) (w358608 j₀)) =
        w358608 j₀ := by
  have hω : L.ω₁ = w358608 j₀ * L.ω₂ := by
    rw [hL₁, hL₂]
    ring
  obtain ⟨w869464, w339460⟩ := hab
  rcases hj with rfl | rfl
  · rcases w869464 with ⟨h, -⟩ | ⟨-, hθ, hN, hl⟩
    · norm_num at h
    have hτ : w358608 0 ^ 2 + (1 : ℤ) * w358608 0 + 1 = 0 :=
      w454028 _ (by simp [w358608])
    have w425588 : θ ^ 2 + ((1 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have w311785 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have w836948 := w055392 L θ w311785
      (w095097 L 1 hω hτ w425588) (w734033 L p a₀)
    refine w049604 p 1 _ θ hτ (w314520 (Or.inr rfl) hτ) w425588 a b l
      (by linear_combination hN) (by simpa using hl) w339460 L hω ha₀ ?_
    rw [w022294, w836948]
    simp [w551388]
  · rcases w869464 with ⟨-, hθ, hN, hl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    have hτ : w358608 1728 ^ 2 + (0 : ℤ) * w358608 1728 + 1 = 0 := by
      simp [w358608]
    have w425588 : θ ^ 2 + ((0 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have w258792 : θ ^ 2 = -1 := by linear_combination hθ
    have w836948 := w687683 L θ w258792
      (w095097 L 0 hω hτ w425588) (w734033 L p a₀)
    refine w049604 p 0 _ θ hτ (w314520 (Or.inl rfl) hτ) w425588 a b l
      (by linear_combination hN) (by simpa using hl) w339460 L hω ha₀ ?_
    rw [w022294, w836948]
    simp [w551388]

end w387988
