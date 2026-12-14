module
public import P.M29196
public import P.M42047
public import P.M00679

@[expose] public section

namespace w387988.w321873

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem w282542 (φ : ZMod p → ℂ) (s t : ZMod p) : ‖w320466 φ s t‖ ≤ w760462 φ ^ 2 := by
  unfold w320466
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * w341795 (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, w979850, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, w760462, sq]

theorem w688497 (hW : w170134) (hU : w412508)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ) (hp : w336002 ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖v137121 (ρ g *ᵥ w558251 (p := p) c τ) (w558251 (p := p) c' τ)‖ ^ 2 ≤
      ((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (w760462 (w558251 (p := p) c τ) ^ 2 * w760462 (w558251 (p := p) c' τ) ^ 2) := by
  classical
  set u := w558251 (p := p) c τ with hu
  set u' := w558251 (p := p) c' τ with hu'
  have w729210 : 5 ≤ p := w982104 hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = w760462 φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w948687 := hW p ρ w729210 hρ g u u'
  have heq : v137121 (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold v137121 dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have w671926 : 0 ≤ w760462 u ^ 2 := by positivity
  have w767234 : 0 ≤ w760462 u' ^ 2 := by positivity
  have w732227 : 0 ≤ w760462 u ^ 2 * w760462 u' ^ 2 := mul_nonneg w671926 w767234
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have w740289 : w760462 u ^ 2 * w760462 u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      w760462 u ^ 2 * w760462 u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) w732227
  have w969836 : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have w220495 : ∀ v : Fin 2 → ZMod p,
      ‖w320466 u (v 1) (v 0)‖ * ‖w320466 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        w760462 u ^ 2 * w760462 u' ^ 2 *
          ((if w527590 p τ.im v ∧ w527590 p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have w247127 := w282542 u (v 1) (v 0)
    have w187560 := w282542 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (w320466 u (v 1) (v 0))
    have w570428 := norm_nonneg (w320466 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : w527590 p τ.im v ∧ w527590 p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ w760462 u ^ 2 * w760462 u' ^ 2 := mul_le_mul w247127 w187560 w570428 w671926
        _ ≤ _ := le_mul_of_one_le_right w732227 (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have w489760 : ‖w320466 u (v 1) (v 0)‖ ≤ w760462 u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ w760462 u ^ 2 / (p : ℝ) ^ 9 * w760462 u' ^ 2 := mul_le_mul w489760 w187560 w570428 (by positivity)
          _ = w760462 u ^ 2 * w760462 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := w740289
      · have hb2' : ‖w320466 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ w760462 u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ w760462 u ^ 2 * (w760462 u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul w247127 hb2' w570428 w671926
          _ = w760462 u ^ 2 * w760462 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := w740289
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖w320466 u (v 1) (v 0)‖ * ‖w320466 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        w760462 u ^ 2 * w760462 u' ^ 2 * ((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => w220495 v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [w498028, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := w948687.trans hsum
    _ = _ := by ring

theorem w202445 (hU : w412508) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : w106290 ρ) (hp : w336002 ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖v137121 (ρ g *ᵥ w558251 (p := p) c τ) (w558251 (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with w423438
  have hK : 0 ≤ K := by positivity
  have h1 := w463296 (w558251 (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := w463296 (w558251 (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := w373595 hρ g hg (w558251 (p := p) c τ) (w558251 (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have w667311 : 0 ≤ w760462 (w558251 (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖w558251 (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖w558251 (p := p) c τ x‖) * ∑ x, ‖w558251 (p := p) c' τ x‖ ≤
      K * (w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ)) := by
    calc _ ≤ (√K * w760462 (w558251 (p := p) c τ)) * (√K * w760462 (w558251 (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem w777819 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) (c : Fin 3 → ZMod 48) :
    w034309 κ c ^ 2 = 0 ∨ w034309 κ c ^ 2 = 1 := by
  unfold w034309
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem w909090 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) (c : Fin 3 → ZMod 48) :
    |(w034309 κ c : ℝ)| = (w034309 κ c : ℝ) ^ 2 := by
  rcases w777819 hκ c with h | h
  · have h0 : w034309 κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (w034309 κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(w034309 κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (w034309 κ c : ℝ)]

theorem w238785 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) : w034309 κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have w713276 : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg w713276] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold w034309
  simpa using h0

theorem w607827 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) : ∃ c, w034309 κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, w034309 κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [w503672 hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem v451351 {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem w843318 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    v137121 (w242384 ρ J φ) ψ = ∑ g ∈ w808351 J, v137121 (w849359 ρ g φ) ψ := by
  unfold v137121 w242384
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem w697745 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, w034309 κ c ≠ 0 → w034309 κ c' ≠ 0 →
      ‖∏ i, v137121 (ρ g *ᵥ w558251 (c i) τ) (w558251 (c' i) τ)‖ ≤
        M * ((∏ i, w760462 (w558251 (p := p) (c i) τ)) * ∏ i, w760462 (w558251 (p := p) (c' i) τ))) :
    ‖v137121 (w849359 ρ g (w453003 κ τ)) (w453003 κ τ)‖ ≤
      M * (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 := by
  rw [w701488 hκ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : w034309 κ c = 0
  · simp [h0]
  by_cases w918091 : w034309 κ c' = 0
  · simp [w918091]
  calc |(w034309 κ c : ℝ)| * |(w034309 κ c' : ℝ)| *
        ‖∏ i, v137121 (ρ g *ᵥ w558251 (c i) τ) (w558251 (c' i) τ)‖ ≤
      |(w034309 κ c : ℝ)| * |(w034309 κ c' : ℝ)| *
        (M * ((∏ i, w760462 (w558251 (p := p) (c i) τ)) * ∏ i, w760462 (w558251 (p := p) (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 w918091) (by positivity)
    _ = _ := by ring

theorem w896269 (hG : w565765) (hp : w336002 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (w034309 κ c : ℝ) ^ 2 * (∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 ≤
      w760462 (w453003 (p := p) κ τ) ^ 2 := by
  set w859874 : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, w760462 (w558251 (p := p) (c i) τ)
  set T : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' =>
    (w034309 κ c : ℂ) * (w034309 κ c' : ℂ) * ∏ i, v137121 (w558251 (p := p) (c i) τ) (w558251 (c' i) τ)
  have w354342 : v137121 (w453003 (p := p) κ τ) (w453003 (p := p) κ τ) = ∑ c, ∑ c', T c c' := by
    have h := w701488 hκ ρ 1 τ
    rw [w974835] at h
    rw [h]
    simp only [map_one, one_mulVec, T]
  have hdiag : ∀ c, T c c = (((w034309 κ c : ℝ) ^ 2 * w859874 c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, w859874, w206583]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(w034309 κ c : ℝ)| * w859874 c * (|(w034309 κ c' : ℝ)| * w859874 c')) := by
    intro c c' w713276
    obtain ⟨i0, w802658⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact w713276 (funext h).symm
    have hb : ∀ i, ‖v137121 (w558251 (p := p) (c i) τ) (w558251 (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (w760462 (w558251 (p := p) (c i) τ) * w760462 (w558251 (p := p) (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := (hG p τ hp hτ hy).2 (c i) (c' i) w802658
        unfold v137121 w760462
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact w118010 _ _
    have w728137 := v451351 (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at w728137
    simp only [Finset.mem_univ, if_true] at w728137
    simp only [T, norm_mul, Complex.norm_intCast, w859874]
    calc |(w034309 κ c : ℝ)| * |(w034309 κ c' : ℝ)| *
          ‖∏ i, v137121 (w558251 (p := p) (c i) τ) (w558251 (c' i) τ)‖ ≤
        |(w034309 κ c : ℝ)| * |(w034309 κ c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, w760462 (w558251 (p := p) (c i) τ)) * ∏ i, w760462 (w558251 (p := p) (c' i) τ))) :=
          mul_le_mul_of_nonneg_left w728137 (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(w034309 κ c : ℝ)| * w859874 c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ w859874 c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ w859874 c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have w795422 : w760462 (w453003 (p := p) κ τ) ^ 2 = (v137121 (w453003 (p := p) κ τ) (w453003 κ τ)).re := by
    rw [w206583, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (w034309 κ c : ℝ) ^ 2 * w859874 c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [w795422, w354342, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [w859874] at hR ⊢
  linarith

end w387988.w321873
