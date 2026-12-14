module
public import P.M20973

@[expose] public section

noncomputable section
namespace w439130.w843312.w448691.w253781

variable {W : Type} [Fintype W] (wt : W → ℝ)

theorem w908447 {M : Type} [Fintype M] (X : M → ℝ) {E lo : ℝ} (hlo : 0 ≤ lo) (hX : ∑ i, X i ≤ E)
    (hX' : ∀ i, -lo ≤ X i) (i : M) : X i ≤ E + Fintype.card M * lo := by
  have h := Finset.single_le_sum (f := fun l => X l + lo) (fun l _ => by linarith [hX' l]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem w373176 {M : Type} [Fintype M] (hwt : ∀ w, 0 ≤ wt w) (lF w635617 : M → W → ℝ) {E lo : ℝ} (hlo : 0 ≤ lo)
    (hF : ∑ i, ∑ w, wt w * lF i w ≤ E) (hB : ∑ i, ∑ w, wt w * w635617 i w ≤ E)
    (w159613 : ∀ i, -lo ≤ ∑ w, wt w * min (lF i w) (w635617 i w)) (i : M) :
    ∑ w, wt w * lF i w ≤ E + Fintype.card M * lo ∧
      ∑ w, wt w * max (lF i w) (w635617 i w) ≤ 2 * E + (2 * Fintype.card M + 1) * lo := by
  have hF' : ∀ i, -lo ≤ ∑ w, wt w * lF i w := fun i => (w159613 i).trans
    (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hwt w))
  have hB' : ∀ i, -lo ≤ ∑ w, wt w * w635617 i w := fun i => (w159613 i).trans
    (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hwt w))
  have h1 := w908447 (fun i => ∑ w, wt w * lF i w) hlo hF hF' i
  have h2 := w908447 (fun i => ∑ w, wt w * w635617 i w) hlo hB hB' i
  refine ⟨h1, ?_⟩
  have hmax : ∑ w, wt w * max (lF i w) (w635617 i w) =
      ∑ w, wt w * lF i w + ∑ w, wt w * w635617 i w - ∑ w, wt w * min (lF i w) (w635617 i w) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := min_add_max (lF i w) (w635617 i w)
    linear_combination (wt w) * this
  rw [hmax]
  linarith [w159613 i]

theorem w389699 {A : Type} [Fintype A] (r ℓ : W → ℝ) (lam : A → W → ℝ)
    (e : A → ℝ) (m η ρ U V : ℝ) (hr : ∑ w, wt w * r w = ρ) (hρ : 0 ≤ ρ) (hm : 1 ≤ m) (hη : 0 ≤ η)
    (he : ∀ b, 0 ≤ e b ∧ e b ≤ 2 ^ Fintype.card A * m) (hU : 0 ≤ U) (w605702 : ∀ b, ∑ w, wt w * lam b w ≤ U)
    (hℓ : ∑ w, wt w * ℓ w ≤ V) :
    (∑ w, wt w * (r w + ∑ b, e b * lam b w + η * m * ℓ w)) / m ≤
      ρ + Fintype.card A * 2 ^ Fintype.card A * U + η * V := by
  have hsum : ∑ w, wt w * (r w + ∑ b, e b * lam b w + η * m * ℓ w) =
      ρ + ∑ b, e b * ∑ w, wt w * lam b w + η * m * ∑ w, wt w * ℓ w := by
    simp only [mul_add, Finset.sum_add_distrib, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => by ring
    · exact Finset.sum_congr rfl fun w _ => by ring
  have hb : ∑ b, e b * ∑ w, wt w * lam b w ≤ Fintype.card A * (2 ^ Fintype.card A * m * U) := by
    calc ∑ b, e b * ∑ w, wt w * lam b w ≤ ∑ _b : A, 2 ^ Fintype.card A * m * U :=
          Finset.sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left (w605702 b) (he b).1).trans
            (mul_le_mul_of_nonneg_right (he b).2 hU)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  rw [hsum, div_le_iff₀ hm0]
  have h3 : η * m * ∑ w, wt w * ℓ w ≤ η * m * V := mul_le_mul_of_nonneg_left hℓ (by positivity)
  nlinarith

theorem w611502 (w502249 : w024890) (hwt : ∀ w, 0 ≤ wt w) {A I : Type} [Fintype A] [Fintype I]
    (L : A → I → W → ℝ) (lam : I → W → ℝ) (c R : A → W → ℝ) (m : A → ℝ) (Q U : ℝ) (hm : ∀ a, 0 < m a)
    (hc : ∀ a, ∑ w, wt w * c a w = 0) (hL : ∀ a i, ∑ w, wt w * L a i w = 0)
    (hloc : ∀ a i w, c a w + m a * (L a i w - lam i w) ≤ R a w) (hQ : ∀ a, (∑ w, wt w * R a w) / m a ≤ Q)
    (hU : ∀ i, ∑ w, wt w * lam i w ≤ U) (a a₀ : A) (i o : I) :
    ∑ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w) ≤ 2 * Q + 2 * U := by
  have := w502249 W A I wt L lam c R m hwt hm hc hL hloc a a₀ i o
  linarith [hQ a, hQ a₀, hU i, hU o]

omit [Fintype W] in
def w521834 {A I : Type} (L : A → I → W → ℝ) (lam : I → W → ℝ) (c R : A → W → ℝ) (m : A → ℝ) (a : A) (i : I)
    (w : W) : ℝ :=
  (R a w - c a w) / m a - (L a i w - lam i w)

omit [Fintype W] in
theorem w558024 {A I : Type} {L : A → I → W → ℝ} {lam : I → W → ℝ} {c R : A → W → ℝ} {m : A → ℝ} {a : A}
    {i : I} {w : W} (hm : 0 < m a) (h : c a w + m a * (L a i w - lam i w) ≤ R a w) : 0 ≤ w521834 L lam c R m a i w := by
  unfold w521834
  rw [sub_nonneg, le_div_iff₀ hm]
  linarith

theorem w242380 {A I : Type} (L : A → I → W → ℝ) (lam : I → W → ℝ) (c R : A → W → ℝ)
    (m : A → ℝ) (a : A) (i : I) (hc : ∑ w, wt w * c a w = 0) (hL : ∑ w, wt w * L a i w = 0) :
    ∑ w, wt w * w521834 L lam c R m a i w = (∑ w, wt w * R a w) / m a + ∑ w, wt w * lam i w := by
  have h : ∀ w, wt w * w521834 L lam c R m a i w =
      (wt w * R a w) / m a - (wt w * c a w) / m a - wt w * L a i w + wt w * lam i w := fun w => by
    unfold w521834; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hL, hc]
  ring

omit [Fintype W] in
theorem w708999 {A I : Type} {L : A → I → W → ℝ} {lam : I → W → ℝ} {c R : A → W → ℝ} {m : A → ℝ}
    {a₀ a₁ : A} {o i : I} {w : W} {Ω : ℝ} (hm : ∀ a, 0 < m a)
    (hloc : ∀ a i, c a w + m a * (L a i w - lam i w) ≤ R a w)
    (h : Ω ≤ lam i w + L a₁ i w - L a₁ o w - 2 * L a₀ i w + L a₀ o w ∨
      Ω ≤ L a₀ o w - L a₁ o w + (R a₀ w - c a₀ w) / m a₀ + (R a₁ w - c a₁ w) / m a₁ + 3 * lam i w -
        3 * L a₀ i w) :
    Ω + (R a₀ w - c a₀ w) / m a₀ ≤ 3 * w521834 L lam c R m a₀ i w + w521834 L lam c R m a₁ o w := by
  have g1 := w558024 (hm a₁) (hloc a₁ i)
  have g2 := w558024 (hm a₀) (hloc a₀ o)
  have w731638 := w558024 (hm a₀) (hloc a₀ i)
  unfold w521834 at g1 g2 w731638 ⊢
  rcases h with h | h <;> linarith

theorem w161788 (w784412 : w989307) (hwt : ∀ w, 0 ≤ wt w) {A I : Type} (L : A → I → W → ℝ) (lam : I → W → ℝ)
    (c R : A → W → ℝ) (m : A → ℝ) (Q U : ℝ) (a₀ a₁ : A) (o i i' : I) (Ω Ω' : W → ℝ) (hm : ∀ a, 0 < m a)
    (hc : ∀ a, ∑ w, wt w * c a w = 0) (hL : ∀ a i, ∑ w, wt w * L a i w = 0)
    (hloc : ∀ a i w, c a w + m a * (L a i w - lam i w) ≤ R a w) (hQ : ∀ a, (∑ w, wt w * R a w) / m a ≤ Q)
    (hU : ∀ i, ∑ w, wt w * lam i w ≤ U) (w976298 : ∑ w, wt w * Ω w = 0) (w492681 : ∑ w, wt w * Ω' w = 0)
    (w721173 : ∀ w, Ω w ≤ lam i w + L a₁ i w - L a₁ o w - 2 * L a₀ i w + L a₀ o w ∨
      Ω w ≤ L a₀ o w - L a₁ o w + (R a₀ w - c a₀ w) / m a₀ + (R a₁ w - c a₁ w) / m a₁ + 3 * lam i w -
        3 * L a₀ i w)
    (hsl' : ∀ w, Ω' w ≤ lam i' w + L a₁ i' w - L a₁ o w - 2 * L a₀ i' w + L a₀ o w ∨
      Ω' w ≤ L a₀ o w - L a₁ o w + (R a₀ w - c a₀ w) / m a₀ + (R a₁ w - c a₁ w) / m a₁ + 3 * lam i' w -
        3 * L a₀ i' w) :
    ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ 8 * (Q + U) + U := by
  set g := w521834 L lam c R m
  have hg : ∀ a i w, 0 ≤ g a i w := fun a i w => w558024 (hm a) (hloc a i w)
  have hsg : ∀ a i, ∑ w, wt w * g a i w ≤ Q + U := fun a i => by
    rw [w242380 wt L lam c R m a i (hc a) (hL a i)]
    linarith [hQ a, hU i]
  have hε : -U ≤ ∑ w, wt w * ((R a₀ w - c a₀ w) / m a₀) := by
    have heq : ∀ w, (R a₀ w - c a₀ w) / m a₀ = g a₀ o w + (L a₀ o w - lam o w) := fun w => by
      simp only [g, w521834]; ring
    simp only [heq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hL]
    have h0 : 0 ≤ ∑ w, wt w * g a₀ o w := Finset.sum_nonneg fun w _ => mul_nonneg (hwt w) (hg a₀ o w)
    linarith [hU o]
  have w137697 := w784412 W wt Ω Ω' (fun w => (R a₀ w - c a₀ w) / m a₀)
    (fun w => 3 * g a₀ i w + g a₁ o w) (fun w => 3 * g a₀ i' w + g a₁ o w) U hwt w976298 w492681
    (fun w => w708999 hm (fun a i => hloc a i w) (w721173 w))
    (fun w => w708999 hm (fun a i => hloc a i w) (hsl' w))
    (fun w => by linarith [hg a₀ i w, hg a₁ o w]) (fun w => by linarith [hg a₀ i' w, hg a₁ o w]) hε
  have hs : ∀ i, ∑ w, wt w * (3 * g a₀ i w + g a₁ o w) ≤ 4 * (Q + U) := fun i => by
    simp only [mul_add, Finset.sum_add_distrib]
    have : ∑ w, wt w * (3 * g a₀ i w) = 3 * ∑ w, wt w * g a₀ i w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [this]
    linarith [hsg a₀ i, hsg a₁ o]
  linarith [hs i, hs i']

theorem w754256 {w229605 g₂ G E η H ρ n V U Q : ℝ} (w406952 : 0 ≤ w229605) (hg : 0 ≤ g₂) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (hη : 0 ≤ η) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hn : 0 < n) (hV : V ≤ G * H) (hV0 : 0 ≤ V)
    (hU : U = 2 * E + (2 * w229605 + 1) * (η * V + ρ / n)) (hQ : Q = ρ + g₂ * U + η * V) :
    8 * (Q + U) + U ≤ (16 + (8 * g₂ + 9) * (2 * w229605 + 2)) * (1 + G) * (E + η * H) +
      (16 + (8 * g₂ + 9) * (2 * w229605 + 2)) * (ρ + ρ / n) := by
  set Y := E + η * (G * H) + ρ + ρ / n with hY
  have w974173 : 0 ≤ ρ / n := div_nonneg hρ hn.le
  have w442535 : η * V ≤ η * (G * H) := mul_le_mul_of_nonneg_left hV hη
  have w897700 : 0 ≤ η * V := mul_nonneg hη hV0
  have hlo : η * V + ρ / n ≤ Y - E := by rw [hY]; linarith
  have w971163 : 0 ≤ η * V + ρ / n := by positivity
  have hUle : U ≤ (2 * w229605 + 2) * Y := by
    rw [hU]
    have h1 : (2 * w229605 + 1) * (η * V + ρ / n) ≤ (2 * w229605 + 1) * (Y - E) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    nlinarith [mul_nonneg w406952 hE]
  have w416294 : 0 ≤ U := by rw [hU]; positivity
  have w597482 : E ≤ Y := by rw [hY]; nlinarith [mul_nonneg hη (mul_nonneg hG hH)]
  have w227398 : Q ≤ (2 + g₂ * (2 * w229605 + 2)) * Y := by
    rw [hQ]
    have h1 : g₂ * U ≤ g₂ * ((2 * w229605 + 2) * Y) := mul_le_mul_of_nonneg_left hUle hg
    have h2 : ρ ≤ Y := by rw [hY]; nlinarith [mul_nonneg hη (mul_nonneg hG hH)]
    have h3 : η * V ≤ Y := by rw [hY]; linarith
    nlinarith
  have w137697 : 8 * (Q + U) + U ≤ (16 + (8 * g₂ + 9) * (2 * w229605 + 2)) * Y := by nlinarith
  have w651264 : Y ≤ (1 + G) * (E + η * H) + (ρ + ρ / n) := by
    rw [hY]; nlinarith [mul_nonneg hG hE, mul_nonneg hη (mul_nonneg hG hH)]
  have hκ : 0 ≤ 16 + (8 * g₂ + 9) * (2 * w229605 + 2) := by positivity
  calc 8 * (Q + U) + U ≤ (16 + (8 * g₂ + 9) * (2 * w229605 + 2)) * Y := w137697
    _ ≤ (16 + (8 * g₂ + 9) * (2 * w229605 + 2)) * ((1 + G) * (E + η * H) + (ρ + ρ / n)) :=
      mul_le_mul_of_nonneg_left w651264 hκ
    _ = _ := by ring

end w439130.w843312.w448691.w253781
