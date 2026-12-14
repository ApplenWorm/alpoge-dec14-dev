module
public import P.M25666
public import P.M63006
public import P.M00703

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma w856020 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma w795678 : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma w066972 (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← w856020, inv_mul_cancel, w795678]

private lemma w451116 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← w856020, mul_inv_cancel, w795678]

private lemma w651442 (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, w066972, one_mulVec] using this

private lemma w837000 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => w573381 (w651442 g (h0.trans (mulVec_zero _).symm))

private lemma w267249 (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [w856020, mulVec_mulVec, Matrix.mul_assoc]

private lemma w697821 (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := w837000 h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, w451116, one_mulVec]
  rw [w267249]
  refine ⟨fun h => (hT _ hu).1 (w651442 h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact w651442 h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma w591855 {n : ℕ} (w143865 : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd w143865 h) (by omega)

end Reduction

section Algebra

private lemma w260633 {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma w144171 {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra w713276
  push Not at w713276
  have h1 := w260633 hab hb
  have h2 := w260633 hac hc
  have h3 := w260633 (Ne.symm w713276.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm w713276.2.1))
  exact w713276.2.2 (by linear_combination s2 - s1)

private lemma w218319 {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma w299342 {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def w687699 : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma w898681 : (w687699 : ℂ) ^ 2 = -1 - w687699 := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma w201361 {z : ℂ} (hz : z.im = 0) : (w687699 : ℂ) ≠ z := by
  intro h
  have := w687699.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def w013892 : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma w671082 : w013892 • w687699 = w687699 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have w713276 : (w687699 : ℂ) + 1 ≠ 0 := by
    intro h
    exact w201361 (z := -1) (by simp) (by linear_combination h)
  simp [w013892]
  field_simp
  linear_combination -w898681

private lemma w614254 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma w261665 {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hβ : ∀ l ∈ L.lattice, β * l ∈ L.lattice)
    (hn : α ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l; rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l; rw [← mul_assoc, hαβ, one_mul]) }
  have hG : L.G n = (α ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    conv_lhs => rw [← e.tsum_eq]
    refine tsum_congr fun l => ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h1 : 1 - (α ^ n)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hn (inv_eq_one.1 h.symm)
  exact (mul_eq_zero.1 (show (1 - (α ^ n)⁻¹) * L.G n = 0 by linear_combination hG)).resolve_left h1

private lemma w750037 : w235363 w687699 = 0 := by
  have m1 : (1 : ℂ) ∈ (w177084 w687699).lattice := (w177084 w687699).ω₁_mem_lattice
  have w066881 : (w687699 : ℂ) ∈ (w177084 w687699).lattice := (w177084 w687699).ω₂_mem_lattice
  have w347094 : (w687699 : ℂ) ^ 3 = 1 := by linear_combination ((w687699 : ℂ) - 1) * w898681
  have a1 : (w687699 : ℂ) * (w177084 w687699).ω₁ ∈ (w177084 w687699).lattice := by
    change (w687699 : ℂ) * 1 ∈ _; rw [mul_one]; exact w066881
  have a2 : (w687699 : ℂ) * (w177084 w687699).ω₂ ∈ (w177084 w687699).lattice := by
    change (w687699 : ℂ) * w687699 ∈ _; rw [← sq, w898681]; exact sub_mem (neg_mem m1) w066881
  have w747348 : (-1 - w687699 : ℂ) * (w177084 w687699).ω₁ ∈ (w177084 w687699).lattice := by
    change (-1 - w687699 : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) w066881
  have w583709 : (-1 - w687699 : ℂ) * (w177084 w687699).ω₂ ∈ (w177084 w687699).lattice := by
    change (-1 - w687699 : ℂ) * w687699 ∈ _
    rw [show (-1 - w687699 : ℂ) * w687699 = 1 by linear_combination -w898681]; exact m1
  have h4 : (w687699 : ℂ) ^ 4 ≠ 1 := by
    rw [show (w687699 : ℂ) ^ 4 = w687699 by linear_combination (w687699 : ℂ) * w347094]
    exact w201361 (by simp)
  have hG := w261665 4 (by linear_combination -w898681)
    (fun l hl => w614254 a1 a2 hl) (fun l hl => w614254 w747348 w583709 hl) h4
  simp [w235363, PeriodPair.g₂, hG]

private lemma w026557 : w325411 I = 0 := by
  have m1 : (1 : ℂ) ∈ (w177084 I).lattice := (w177084 I).ω₁_mem_lattice
  have w066881 : Complex.I ∈ (w177084 I).lattice := (w177084 I).ω₂_mem_lattice
  have a1 : Complex.I * (w177084 I).ω₁ ∈ (w177084 I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact w066881
  have a2 : Complex.I * (w177084 I).ω₂ ∈ (w177084 I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have w747348 : -Complex.I * (w177084 I).ω₁ ∈ (w177084 I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem w066881
  have w583709 : -Complex.I * (w177084 I).ω₂ ∈ (w177084 I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have w911673 : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := w261665 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => w614254 a1 a2 hl) (fun l hl => w614254 w747348 w583709 hl) w911673
  simp [w325411, PeriodPair.g₃, hG]

private lemma w646203 {τ : ℍ} (h4 : w235363 τ = 0) : w383786 τ = 0 := by
  simp [w383786, h4]

private lemma w726322 {τ : ℍ} (hΔ : w062041 τ ≠ 0) (w911673 : w325411 τ = 0) :
    w383786 τ = 1728 := by
  have hD : w062041 τ = w235363 τ ^ 3 / 1728 := by simp [w062041, w911673]
  have h4 : w235363 τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have w110434 : w235363 τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [w383786, hD]
  field_simp

private lemma w857825 : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma w531111 (u : Fin 2 → ZMod p) :
    w013892.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [w013892, mulVec, dotProduct, Fin.sum_univ_two]

private lemma w763153 (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma w222729 {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma w436337 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    w013892.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ w013892.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast w591855 (n := 3) (by norm_num) (by omega)
  rw [w531111]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact w222729 hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact w222729 hu0 (by linear_combination -h0 + hu0)

private lemma w498951 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (w013892 * w013892).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (w013892 * w013892).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast w591855 (n := 3) (by norm_num) (by omega)
  rw [w856020, ← mulVec_mulVec, w531111, w531111]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact w222729 hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact w222729 (by linear_combination h1 - hu1) hu1

private lemma w028608 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast w591855 (n := 2) (by norm_num) (by omega)
  rw [w763153]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact w222729 (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact w222729 hu0 (by linear_combination h1 - hu0)

private lemma w364985 {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma w486829 (hp : 1000 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (w452652 : Finset SL(2, ℤ)) (hcard : w452652.card ≤ 3) (hfix : ∀ R ∈ w452652, R • τ = τ)
    (w573381 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ w452652,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := w452652.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, w998494⟩ := w583282 _ S _ hc fun v w961853 => by
    obtain ⟨R, hR, h⟩ := w573381 v (by simpa using w961853)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have w387345 : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := w066972 (p := p) g
  rcases w998494 with hg | hg
  · exact ⟨g⁻¹ * R, by rw [w856020, ← hg, hinv], w387345⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, w387345]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, w856020, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma w921358 {p : ℕ} [Fact p.Prime] (w143018 : w786731)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : w102959 p a τ = w102959 p b τ) :
    a = b ∨ a = -b := by
  by_contra w713276
  push Not at w713276
  exact (w143018 p a b ha hb w713276.1 w713276.2).1 τ h

private lemma w475658 {p : ℕ} [Fact p.Prime] (w143018 : w786731) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : w102959 p a τ ≠ w102959 p b τ :=
  (w143018 p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma w032256 {p : ℕ} [Fact p.Prime] (w769049 : w341627) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    w709496 k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = w709496 k p v τ := by
  have := w769049 k p R v τ
  rwa [hR] at this

theorem w488594 (w769049 : w341627) (w143018 : w786731) (w513829 : w871048)
    (w065034 : w207341) (hF : w513139) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = w709496 k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := w009831 hF τ
  have w729210 : 5 ≤ p := by omega
  by_cases h4 : w235363 τ = 0
  ·
    have w911673 : w325411 τ ≠ 0 := fun w911673 => hΔ (by simp [w062041, h4, w911673])
    obtain ⟨h₀, hh₀⟩ := (w513829.2 w687699 τ).1 (by
      rw [← w065034, ← w065034, w646203 h4, w646203 w750037])
    obtain ⟨R, w726349⟩ : ∃ R, R = h₀ * w013892 * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', w670018⟩ : ∃ R', R' = h₀ * (w013892 * w013892) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := w726349 ▸ w364985 hh₀ w671082
    have hR' : R' • τ = τ :=
      w670018 ▸ w364985 hh₀ (by rw [mul_smul, w671082, w671082])
    have w181890 : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← w856020, w726349, w670018]; congr 1; group
    refine w486829 hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v w573381
    have hA := w697821 h₀ w013892 (w436337 w729210) w573381
    have hB := w697821 h₀ (w013892 * w013892) (w498951 w729210) w573381
    rw [← w726349] at hA
    rw [← w670018] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := w837000 R w573381
    have w500740 : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := w837000 R' w573381
    have hAB := w697821 h₀ w013892 (w436337 w729210) hAv
    rw [← w726349, mulVec_mulVec, ← w181890] at hAB
    have w778835 : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        w102959 p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = w102959 p w τ ^ 3 := fun w T hT =>
      w299342 w911673 hΔ (w032256 w769049 2 hT w)
    have hx := w144171 (w475658 w143018 w573381 hAv hA τ) (w475658 w143018 w573381 w500740 hB τ)
      (w475658 w143018 hAv w500740 hAB τ) (w778835 v R hR) (w778835 v R' hR')
      (w299342 w911673 hΔ (h 2 v w573381))
    have w247319 := w837000 g w573381
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [w795678, one_mulVec]
      exact w921358 w143018 w247319 w573381 hx
    · exact ⟨R, by simp, w921358 w143018 w247319 hAv hx⟩
    · exact ⟨R', by simp, w921358 w143018 w247319 w500740 hx⟩
  by_cases w911673 : w325411 τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (w513829.2 I τ).1 (by
      rw [← w065034, ← w065034, w726322 hΔ w911673,
        w726322 (w009831 hF I) w026557])
    obtain ⟨R, w726349⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := w726349 ▸ w364985 hh₀ w857825
    refine w486829 hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v w573381
    have hA := w697821 h₀ ModularGroup.S (w028608 w729210) w573381
    rw [← w726349] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := w837000 R w573381
    have w110434 : w235363 τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := w218319 (w475658 w143018 w573381 hAv hA τ)
      (w299342 w110434 hΔ (w032256 w769049 1 hR v)) (w299342 w110434 hΔ (h 1 v w573381))
    have w247319 := w837000 g w573381
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [w795678, one_mulVec]
      exact w921358 w143018 w247319 w573381 hx
    · exact ⟨R, by simp, w921358 w143018 w247319 hAv hx⟩
  ·
    refine w486829 hp τ g {1} (by simp) (by simp) fun v w573381 => ⟨1, by simp, ?_⟩
    rw [w795678, one_mulVec]
    exact w921358 w143018 (w837000 g w573381) w573381
      (w299342 (mul_ne_zero h4 w911673) hΔ (h 0 v w573381))

end w387988
