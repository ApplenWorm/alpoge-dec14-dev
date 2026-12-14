module
public import P.M31420
public import P.M30579
public import P.M16413
public import P.M35857

@[expose] public section

namespace w387988
namespace w746386
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def v633096 {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem w573833 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem w676076 {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : v633096 a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (v633096 x b / v633096 a b) • a + (v633096 a x / v633096 a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [v633096] <;> ring

private theorem w829247 {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : v633096 a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold v633096 at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem w434889 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (w592256 : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at w592256
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * w592256
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * w592256

private theorem w508748 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : w903213 J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : v633096 x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := w829247 hx h
  have h2 := w434889 J w513829.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact w513829.2 μ (by linear_combination h4)
  · exact hx h4

private theorem w782143 {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    v633096 (x ᵥ* M) (y ᵥ* M) = v633096 x y * M.det := by
  simp [v633096, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem w857933 {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, v633096 (h x) (h y) = δ * v633096 x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, w573833, w573833]
  refine ⟨v633096 (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have w713276 : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := w829247 w713276 h0
    rw [← w573833] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [v633096, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem w063400 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : w903213 J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (w411111 : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (w296595 : ∀ a ∈ S, f a ∈ S) (w527694 : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, v633096 (f a) (f b) = t * v633096 a b) : t = 1 ∨ t = -1 := by
  have w387345 : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → v633096 a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [w676076 h x]
    exact S.add_mem (w387345 _ _ ha) (w387345 _ _ hb)
  obtain ⟨c, hc, μ, hμ, w225853⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, w234599, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := w829247 hc (htop c (f c) w234599 (w296595 c w234599))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra w532320
      have : c ᵥ* J ∈ S := by
        have := w387345 k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ w532320, one_smul] at this
      exact w508748 w513829 hc (htop c _ w234599 this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply w508748 w513829 hc; rw [h]; simp [v633096]
      refine ⟨![1, 0], hc, ?_⟩
      rcases w527694 ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, w411111, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases w527694 d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (w225853 _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (w225853 _ this)
  have hcd := w508748 w513829 hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold v633096 at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have w344415 : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have w989617 : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [w344415, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * w989617
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem w826259 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    v633096 (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * v633096 x y * M.det := by
  simp [v633096, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem v768555 {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem w724615 (p : ℕ) (hp : p.Prime) (w739633 : 20 ≤ p) :
    ∃ n s k, w629690 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold w629690
  have w376869 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have w977972 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases w977972 with w977972 | w977972
  · rcases w376869 with w376869 | w376869 | w376869 | w376869
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases w376869 with w376869 | w376869 | w376869 | w376869
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (w310518 : WeierstrassCurve K)

private theorem w245802 (h : w689465 v w310518) : w824528 v w310518 0 = 1 := by
  have : √(v w310518.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [w824528, this]

private theorem w980556 (h : w689465 v w310518) (P : w310518.toAffine.Point) :
    √(v w310518.b₈) ≤ w824528 v w310518 P ∧ w824528 v w310518 P ≤ 1 ∧ 0 < w824528 v w310518 P := by
  have w376869 : 0 < v w310518.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v w310518.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr w376869).trans_le (le_max_right _ _)

variable (hL : w419614) (w573381 : IsNonarchimedean v) (h : w689465 v w310518)
include hL w573381 h

private theorem w780086 (P Q : w310518.toAffine.Point) (hQ : w824528 v w310518 Q = 1) :
    w824528 v w310518 (P + Q) = w824528 v w310518 P := by
  obtain ⟨hs, hs1, hs0⟩ := w980556 v w310518 h P
  have w451795 := hL K v w310518 w573381 h P Q _ 1 rfl hQ.symm
  have w376869 : v w310518.b₈ / (w824528 v w310518 P * 1) ≤ w824528 v w310518 P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left w376869, mul_one] at w451795
  have hm : w824528 v w310518 (P + Q) ∈
      ({w824528 v w310518 (P + Q), w824528 v w310518 (P - Q)} : Multiset ℝ) := by simp
  rw [w451795] at hm
  simpa using hm

private theorem w479047 (Q : w310518.toAffine.Point) :
    w824528 v w310518 (-Q) = w824528 v w310518 Q := by
  obtain ⟨hs, hs1, hs0⟩ := w980556 v w310518 h Q
  have w451795 := hL K v w310518 w573381 h 0 Q 1 _ (w245802 v w310518 h).symm rfl
  have w376869 : v w310518.b₈ / (1 * w824528 v w310518 Q) ≤ 1 * w824528 v w310518 Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left w376869, one_mul] at w451795
  have hm : w824528 v w310518 (0 - Q) ∈
      ({w824528 v w310518 (0 + Q), w824528 v w310518 (0 - Q)} : Multiset ℝ) := by simp
  rw [w451795] at hm
  simpa using hm

private theorem w129521 (P Q : w310518.toAffine.Point) (hPQ : w824528 v w310518 P = w824528 v w310518 Q) :
    w824528 v w310518 (P + Q) = 1 ∨ w824528 v w310518 (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := w980556 v w310518 h P
  have w451795 := hL K v w310518 w573381 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at w451795
  have hm : (1 : ℝ) ∈ ({1, max (w824528 v w310518 P * w824528 v w310518 P)
      (v w310518.b₈ / (w824528 v w310518 P * w824528 v w310518 P))} : Multiset ℝ) := by simp
  rw [← w451795] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem w104921 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    (w465311 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : w316265 W) = 0 from rfl, map_zero]
    simp
  | some h => simp [w465311, WeierstrassCurve.Affine.Point.map_some]

end w746386

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open w746386 in
theorem w343161 : w746386 := by
  intro hL w170526 w703352 w900837 w241762 w577424 hMod F _ _ W p w hΔ hp w796932 hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w365514 : 0 < w698702 w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold w698702; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ w698702 w (w420111 W)
  · nlinarith
  push Not at hj
  obtain ⟨v, w573381, w498977, w092302⟩ := w410670.w946599 w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with w902749
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [w902749]; exact_mod_cast this
  have hj0 : w420111 W ≠ 0 := by
    intro h; rw [h] at hj; simp [w698702] at hj
  have w361038 : v (algebraMap F _ (w420111 W)) = N ^ (-w698702 w (w420111 W)) := w498977 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-w698702 w (p : F)) := by
    rw [← w498977 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have w249587 : 1 < v (algebraMap F _ (w420111 W)) := by rw [w361038]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨w492572, w780697, r, w647932, hu2, w925635, w827809, e, he⟩ := w628039.w144128 w170526 v w573381 W hΔ w249587
  have hoff : ∃ T : w316265 w492572, p • T = 0 ∧
      w824528 v (w492572.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra w264725
    push Not at w264725
    have h := w376084.w767368 w703352 v w573381 w492572 w647932 w925635 p (by omega) w264725
    have w684780 : v (algebraMap F (AlgebraicClosure F) w492572.Δ) = N ^ (w698702 w (w420111 W)) := by
      rw [eq_inv_of_mul_eq_one_left w827809, w361038, _root_.zpow_neg, inv_inv]
    rw [hvp, w684780, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨w744651, w129685, w404670⟩ := hoff
  set w310518 := w492572.baseChange (AlgebraicClosure F) with w939007
  have hx : ∀ X : w316265 W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ w780697 := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) w780697 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, w824528 v w310518 (e.symm (w465311 W σ P)) = w824528 v w310518 (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have w775050 : w465311 W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [w465311, WeierstrassCurve.Affine.Point.map_some] at h
    have w689345 : (e.symm (w465311 W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ w775050, hx _ hP, w104921, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold w824528
    rw [w689345, hσ]
  obtain ⟨w240417, J, w369194, w513829, hcomm⟩ := hN
  obtain ⟨n, s, k, w139591⟩ := w724615 p hp w796932
  obtain ⟨κ, hκ⟩ := w241762 n w139591.1
  obtain ⟨ρ, hρ⟩ := w577424 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, w245098, -⟩ := hMod _ _ hc
  obtain ⟨eg, w085608, ζ, hbg, -, hζ, hact⟩ := w900837 F W p n s k κ ρ ι τ μ hΔ (by omega) w139591 hκ hρ w245098
  have w637320 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, w445839, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := v768555 w240417 w369194.1 w369194.2 w240417 (w465311 W σ)
    obtain ⟨h, hh⟩ := v768555 eg hbg.1 hbg.2 w240417 (AddMonoidHom.id _)
    have w742969 : Function.Injective h := fun a b hab => w369194.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, w252856⟩ := w857933 h w742969
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, v633096 (f a) (f b) = t * v633096 a b := by
      intro a b
      have h1 := w252856 (f a) (f b)
      rw [hhf, hhf, w826259, w252856 a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have w411111 : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply w369194.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | w824528 v w310518 (e.symm (w240417 a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [w780086 v w310518 hL w573381 w925635 _ _ hb, ha]
        zero_mem' := by simp [w245802 v w310518 w925635]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [w479047 v w310518 hL w573381 w925635, ha] }
    have w903681 : ∀ a, a ∈ S ↔ w824528 v w310518 (e.symm (w240417 a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := w369194.2 (e w744651) (by rw [← map_nsmul, w129685, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [w903681, ha, e.symm_apply_apply] at this
      exact w404670 this
    have w296595 : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [w903681] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have w527694 : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : w824528 v w310518 (e.symm (w240417 (f a))) = w824528 v w310518 (e.symm (w240417 a)) := by
        rw [hf, hinv σ hσ]
      rcases w129521 v w310518 hL w573381 w925635 _ _ heq with h1 | h1
      · right; rw [w903681, map_add, map_add]; exact h1
      · left; rw [w903681, map_sub, map_sub]; exact h1
    rcases w063400 w513829 f sg w411111 S hS w296595 w527694 t ht with rfl | rfl
    · left; rw [w445839, ZMod.val_one, pow_one]
    · right
      rw [w445839, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, w637320, one_pow]
  have h1 := w092302 ζ w637320 hζ1 hpm1
  have h2 := w410670.w868225 w p hp
  omega

end w387988
