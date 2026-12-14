module
public import P.M30909
public import P.M27675
public import P.M75111
public import P.M54317
public import P.M68412
public import P.M43155
public import P.M39187
public import P.M97068

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma w716871 {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at w588651
  have hn : n = 0 := by
    rcases w588651 with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma w438199 {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : w464293 L Λ s) :
    w464293 L' Λ' (s.image (c⁻¹ * ·)) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  have hcc : ∀ t : ℂ, c * (c⁻¹ * t) = t := fun t ↦ mul_inv_cancel_left₀ hc t
  refine ⟨fun z hz ↦ (hΛ z).2 (hle ((hL z).1 hz)), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    rw [hΛ, hL, hcc]
    exact hmem t ht
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl _ t' ht' rfl h
    rw [hL, mul_sub, hcc, hcc] at h
    rw [hinj t ht t' ht' h]
  · intro z hz
    rcases hcov (c * z) ((hΛ z).1 hz) with h | ⟨t, ht, h⟩
    · exact Or.inl ((hL z).2 h)
    · refine Or.inr ⟨c⁻¹ * t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [hL, mul_sub, hcc]
      exact h

private lemma w155512 {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * w030968 p a τ ∈ (w177084 τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * w030968 p a τ = (a 0).val - (a 1).val * τ := by
    rw [w030968]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [w177084]
  push_cast
  ring

private lemma w474252 {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : w030968 p a τ - w030968 p b τ ∈ (w177084 τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [w177084, w030968] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := w716871 h0
  have w107972 : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact w107972 _ _ m h₀
  · exact (w107972 _ _ n h₁).symm

private lemma w684936 {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : w464293 (w177084 τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : w030968 p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := w428727 _ _ s hs _ h
  have h₂ := w155512 τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : w030968 p a τ ∈ (w177084 τ).lattice := by
    have e : w030968 p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * w030968 p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * w030968 p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination w030968 p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine w474252 (τ := τ) (b := 0) ?_
  simpa [w030968] using hx

section w877358

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma w959304 (w855606 : w026095 ι w K hK v) {x : L}
    (hx : 0 ≤ w698702 w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [w855606 x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma w789117 (w855606 : w026095 ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [w855606 x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold w698702
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma w578776 (w855606 : w026095 ι w K hK v) {n : ℕ} (w143865 : n ≠ 0)
    (hn : w698702 w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, w855606 _ (Nat.cast_ne_zero.2 w143865), hn, neg_zero, zpow_zero]

end w877358

theorem w390517 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = w949631 τ) (w462557 : 0 ≤ w698702 w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : w464293 (w177084 τ) Λ₁ s₁) (hs₂ : w464293 (w177084 τ) Λ₂ s₂)
    (hw : w698702 w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (w237598 : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (w665027 : ∀ k v, ι (ξ 0 k v) = w568242 k Λ₁ (w030968 p v τ))
    (w865909 : ∀ k v, ι (ξ 1 k v) = w568242 k Λ₂ (w030968 p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : w062041 τ = w027482 (w177084 τ) := by
    simp only [w062041, w235363, w325411, w027482]
    ring
  have hD0 : w027482 (w177084 τ) ≠ 0 := hD ▸ w803799 τ
  obtain ⟨c, w348897⟩ :=
    IsAlgClosed.exists_pow_nat_eq (w027482 (w177084 τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using w348897.symm)
  obtain ⟨M, hM, w793654, w035247, -⟩ := w577245 (w177084 τ) hc
  obtain ⟨w911233, w424689, -, -, -⟩ := w577245 Λ₁ hc
  obtain ⟨w356758, w760597, -, -, -⟩ := w577245 Λ₂ hc
  have w721148 := w438199 hc hM w424689 hs₁
  have w623010 := w438199 hc hM w760597 hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : w027482 M = 1 := by
    have e : w027482 M = c ^ 12 * w027482 (w177084 τ) := by
      simp only [w027482, w793654, w035247]
      ring
    rw [e, w348897, inv_mul_cancel₀ hD0]
  have w513829 : w383786 τ = ι j := by rw [hj]; exact w506107 τ
  have w095254 : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← w513829, w383786, hD, w235363, w793654]
    have e : (c ^ 4 * (w177084 τ).g₂) ^ 3 = c ^ 12 * (w177084 τ).g₂ ^ 3 := by ring
    rw [e, w348897]
    field_simp
    ring
  have w343075 : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [w027482] at h
    linear_combination (-1728) * h + w095254
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have w783496 : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← w095254]
      field_simp
    rw [e]
    exact halg _
  have w742277 : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← w343075]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, w206037⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [w206037]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, w855606, w300867, w233079, w216465⟩ := w105160 ι w M w783496 w742277 hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      w698702 w (x : L) = 0 := by
    intro x y hxy hy
    refine w870940 hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have w291978 : v 2 = 1 := by
    have h := w578776 w855606 (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [w206037]; ring) (by omega))
    simpa using h
  have w677075 : v 3 = 1 := by
    have h := w578776 w855606 (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [w206037]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    w578776 w855606 hm0.ne' (hw' m 6 (by rw [w206037]; ring) (by norm_num))
  have w191725 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, w291978, w677075]
    norm_num
  have w932071 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, w677075]
    norm_num
  have w815212 : v ⟨ι j, hK j⟩ ≤ 1 := w959304 w855606 w462557
  have hv₂ : v ⟨M.g₂, w300867⟩ ≤ 1 := by
    have e : (⟨M.g₂, w300867⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact w095254)
    have h := congrArg v e
    rw [map_mul, map_pow, w191725, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ w815212)
  have w738076 : v ⟨M.g₃, w233079⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, w233079⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact w343075)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, w191725, w932071, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le w815212 w191725.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * w030968 p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = w030968 p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact w474252 h
  obtain ⟨Z, w512847⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have w230561 : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [w512847] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have w659849 : Z.card = p ^ 2 - 1 := by
    rw [w512847, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have w435328 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := w230561 z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * w030968 p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * w030968 p a τ) := by
      rw [w206037]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (w155512 τ a) _
  have w675658 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := w230561 z hz
    obtain ⟨b, -, rfl⟩ := w230561 z' hz'
    rw [hfinj a b h]
  have w641926 : ∀ z ∈ Z, z ∉ w911233.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := w230561 z hz
    rw [w424689, hcf]
    exact w684936 hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) w237598) ha
  have w369588 : ∀ z ∈ Z, z ∉ w356758.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := w230561 z hz
    rw [w760597, hcf]
    exact w684936 hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) w237598) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [w659849, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have w244077 : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : w568242 k w911233 z ∈ K)
      (h₂ : w568242 k w356758 z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := w230561 z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show w568242 k w911233 (f a) - w568242 k w356758 (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [w688565 k hc w424689, w688565 k hc w760597, hcf, ← w665027, ← w865909, map_sub]
    rw [e]
    exact w789117 w855606 (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, w186242, w759487, ha, hcd, w937357⟩ :=
    w889658 M K v w291978 w677075 w300867 w233079 hv₂ w738076 hΔ hm0 hvm w216465 w721148 w623010
      (by rw [hcard, w206037]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, w206037]; exact ⟨p * (s₁.card + 1), by ring⟩) Z w435328 w641926 w369588 w675658 hZc w244077
  have heq := w611962 w721148 w623010 he hl w186242 w759487 ha hcd w937357
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ w911233.lattice := fun z ↦ by
    rw [w424689, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ w356758.lattice := fun z ↦ by
    rw [w760597, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end w387988.v622112
