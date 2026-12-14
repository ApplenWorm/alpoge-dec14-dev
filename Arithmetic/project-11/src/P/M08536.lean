import P.M76491

section

noncomputable section
namespace w403962.w759676
open MvPolynomial _root_.NumberField IsDedekindDomain
namespace w095991

private theorem w190189 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) :
    a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

private theorem w568252 {L : Type} [Field L] [NumberField L] (w : w897378 L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) : w397832 w q a = -w397832 w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases w190189 h with rfl | rfl <;> simp
  rw [w397832, w397832, w481559, this, WithZero.log_inv, ← neg_div, w481559,
      w481559]
  push_cast
  rfl

private theorem w239928 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases w190189 h with rfl | rfl <;> simp

private theorem w986138 {L : Type} [Field L] [NumberField L] (w : w897378 L) (y :
    L)
    {N : ℕ} (hN : N ≠ 0) : w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
    fun h => by rw [h, one_pow]⟩

theorem w797177 {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) :
    H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support)
    (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans
      ((degreeOf_le_totalDegree H i).trans h))

theorem w076696 {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s)
    (hm : 0 < m) (hX : 2 ≤ X) (w513829 : J ≤ m * Real.log X) (h : w759676.w764877 κ m J t) :
    w739731 X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, w891873⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, w891873⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : w439130.v023688 (H.coeff a) ≤ Real.log X :=
      le_of_mul_le_mul_left ((hc a).trans w513829) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((w797177 hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))

private theorem w194281 {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (w718680 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b) (hY : J / (n + 2) ≤ Y) (w513829 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) :
    J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have w277002 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have w847787 : 0 ≤ J := le_trans (by positivity) w513829
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ w277002 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have w279962 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left w279962 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ w277002]
    refine le_trans ?_ w513829
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this w277002.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

private theorem v748800 (hH : w757616 G) (hS : w344966 G) (hW : w811703 d G w668957)
    (hP : w551459) (hF : w331583) (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1)
    {X b s r m n : ℕ} (S₀ : v750023 X b s r (w913974 d x₀)) (hsr : s + r = d) (hs : 0 < s)
    (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : w351061.ht x₀ / (n + 2) ≤ w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d)
    (w513829 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ w351061.ht x₀) (w422429 : Real.log X ≤ w351061.ht x₀)
    (ht : w668957 (G b) m * Real.log X ≤ w351061.ht x₀) :
    w739731 X (G b) S₀.v812463 ∨ w759676.w764877 (G (G b)) m (w351061.ht x₀)
        S₀.v812463 := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, w387345, hat, hgen, w557112, hfr⟩
  obtain ⟨w, H, τ, w573637, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen w557112
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, w402477⟩ := hfr w573637 hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX w387345 ht hat
    (hH X b s r d F x₀ S₀ hd hX hb w422429) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, w063764⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).v080867 ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [w063764])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.w691678 Empty.elim S₀.v812463 ϑ (w q) (β q) =
        w401505 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [w972680.w691678, w401505]
      refine if_congr ?_ rfl rfl
      simp only [hβ, v719381.v080867, w986138 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right
        (q := fun a => (w q).valuation L ((H q a).v929462 ζ fun i => σ i x₀) = 1)
    simp only [fun q => w568252 (w q) (q : Nat.Primes) (hph q), eps, w239928 τ w402477,
      sub_neg_eq_add]
    exact (w194281 hs (by omega) hat.card (hn.trans hG) hY w513829).trans hsum

theorem w894557 {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have w828684 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have w468464 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have w079641 : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos w468464
  have w702372 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ w828684).2 (by linarith)
  have w477127 : X ≤ ⌊Real.exp (J / Q)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have w677121 : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := w468464.trans (Nat.cast_le.2 w477127)
  refine ⟨_, w477127, ?_, ?_⟩
  · rw [← le_div_iff₀' w828684, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ w828684] at h₂
    push_cast
    linarith

def v317341 (b : ℕ) (a : Fin d → ℚ) : v750023 2 b d 0 a where
  left := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl _)
  right := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.refl _) (Equiv.sumEmpty (Fin d) (Fin 0))
  inv := by
    have one : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 2 ^ b := fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    exact ⟨by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      fun _ _ => one _ _, fun _ _ => one _ _⟩
  scale := 1
  w087159 := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  w211844 := fun i => i.elim0

end w095991
open w095991

theorem w742156 : w095991 := by
  intro d G w668957 _ hG hD w512847 hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < w821661 G w668957 s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [w821661]
      omega
  have w279962 : 0 ≤ w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (w439130.w293640 x₀) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ w704379 G w668957 d n := Nat.cast_nonneg _
  have hC : (w704379 G w668957 d n : ℝ) ≤ w351061.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : w351061.ht x₀ / (n + 2) ≤
      w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) ≤
        w351061.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have w920414 : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X →
      v750023 X b s r (w913974 d x₀) →
      w821661 G w668957 s b * Real.log X ≤ w351061.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S w513829
      obtain rfl : r = d := by omega
      exact (w512847 X b r F x₀ hd hX (by omega) S).not_ge w513829
    | succ s ih =>
      intro r b X hr hb hX S w513829
      have w033666 : G^[4] b = G (G (G (G b))) := rfl
      rw [w821661, w033666] at w513829
      have w828684 := pos s (G (G (G (G b))))
      generalize hQ : w821661 G w668957 s (G (G (G (G b)))) = Q at w513829 w828684
      push_cast at w513829
      have w079641 : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log two_pos (by exact_mod_cast hX))
      have w702372 : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ w668957 (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left w702372 (Nat.one_le_cast.2 w828684)
      have w823203 : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X :=
        mul_le_mul_of_nonneg_left w079641 (Nat.cast_nonneg _)
      have w748634 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have w874698 : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', w477127, hX1, hX2⟩ := w894557 (J := w351061.ht x₀) w828684 hX (by linarith)
      have u1 := up b
      have w780697 := up (G b)
      have w991243 := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : w739731 X' (G (G (G b))) S.v812463 := by
        rcases v748800 (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le
          (by omega) hY (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX w477127 (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans w477127) le_rfl ?_
            (w076696 s.succ_pos (by omega) (hX.trans w477127) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX w477127 (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans w477127) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans w477127) S'' (hQ ▸ hX1)
  refine w920414 d 0 _ 2 rfl le_rfl le_rfl (v317341 _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]

end w403962.w759676
