module

public import P.M26907
public import P.M39691
public import P.M40566
public import P.M45078
public import P.M56326
public import P.M23469
public import P.M43692
public import P.M17171
public import P.M09036

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w263595

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w943863

theorem w470335 (E : w541013 L) {v : w541013.w556548 L} {s : ℝ} (hs : 0 < s)
    (w573381 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.w740982 v τ k μ : ℝ) ≤ s := by
  set v' : w541013.w556548 L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact w573381 τ j d
  have h2 : (E.w740982 v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast w541013.w777362.w528179.w228148 E h1 τ k μ
  have h3 : (E.w740982 v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.w740982 v τ k μ : ℝ) := by
    simp only [w541013.w740982, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.w740982 v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.w740982 v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem w231238 (E : w541013 L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold w541013.flat
  apply Nat.floor_le_of_le
  by_cases w713276 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j).Nonempty
  · obtain ⟨y, hy⟩ := w713276
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp w713276, Real.sInf_empty]
    positivity

theorem w146585 (E : w541013 L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold w541013.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have w713276 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := w713276
  have w029106 : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left w029106
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.w317654 j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.w317654 j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem w774056 (E : w541013 L) {m q : ℕ} (h : E.w450967 m m q) : E.v886155 m (m / 2) q := by
  apply w541013.w171800 (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.w982104
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem w849280 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (hx : 3 ≤ w231743.x) (p : R.supp) (hp : p ∈ R.w361913) :
    1 ≤ w231743.w246276 ∧ (w231743.w246276 : ℝ) ≤ R.Z ∧ (w231743.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < w231743.w226739 p.1 ∧
      w231743.w226739 p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ w231743.w226739 p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have w512847 : (100 : ℝ) ≤ R.Z := R.w472339
  have w019127 : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
  have w190203 : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.w128842
  have w921384 : (R.q₀ : ℝ) ^ 3 * w231743.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.w357577
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have w418287 : w231743.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) w921384
  have w463900 : 0 < Real.log w231743.x := Real.log_pos (by linarith)
  have w701380 : Real.log w231743.x ≤ w231743.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ w231743.w246276 := Nat.ceil_pos.mpr (by positivity)
  have w946823 : (1 : ℝ) ≤ w231743.w246276 := by exact_mod_cast hm1
  have w683818 : (w231743.w246276 : ℝ) ≤ w231743.x ^ (8 : ℕ) := by
    have h1 : (w231743.w246276 : ℝ) < w231743.x * Real.log w231743.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log w231743.x ^ 2 ≤ w231743.x ^ 2 := pow_le_pow_left₀ w463900.le w701380 2
    have h3 : w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x * w231743.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ w231743.x ^ 3 := one_le_pow₀ hx1
    have w911673 : (2 : ℝ) ≤ w231743.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have w376869 : w231743.x ^ 3 * 2 ≤ w231743.x ^ 3 * w231743.x ^ 5 := mul_le_mul_of_nonneg_left w911673 (by positivity)
    have h7 : w231743.x ^ 8 = w231743.x ^ 3 * w231743.x ^ 5 := by ring
    have w004267 : w231743.x * w231743.x ^ 2 = w231743.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have w158248 : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.w423972
      omega
  have w460004 : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).w982104
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have w169846 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast w158248
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < w231743.h := lt_of_lt_of_le (by positivity) R.w723118
  have ha0 : 0 < w231743.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = w231743.a₀ / (R.q₀ : ℝ) ^ 3 := (R.w174129 p.1 p.2).trans R.β_eq
  have w497236 : w231743.w226739 p.1 = w231743.w246276 * w231743.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have w186940 : 0 < w231743.w226739 p.1 := by rw [w497236]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * w231743.w246276 ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left w683818 (by positivity)) w921384
  refine ⟨hm1, ?_, ?_, ?_, w186940, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ w231743.x ^ (8 : ℕ)) hq3]
  · refine le_trans w231743.w420302 (le_trans ?_ R.w357577)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ w231743.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) w019127.le)
    rw [hA, hβ, w497236, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : w231743.w246276 * w231743.a₀ * (R.q₀ : ℝ) ^ 3 ≤ w231743.a₀ * R.Z := by nlinarith
    have h2 : w231743.a₀ * R.Z ≤ w231743.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, w497236, div_le_div_iff₀ (by positivity) hP0]
    have h1 : w231743.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ w231743.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left w169846 ha0.le
    have h3 : 0 ≤ w231743.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right w946823 h3]
  · have hr : w231743.x ^ (-8 : ℝ) = (w231743.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast w231743.x 8
    rw [hr, hβ, w497236, pow_one]
    show w231743.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ w231743.w246276 * w231743.a₀ / ((p.1.1.P : ℕ) : ℝ) * (w231743.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * w231743.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul w169846 w418287 (by positivity) (by positivity)
    have h2 : w231743.a₀ * (((p.1.1.P : ℕ) : ℝ) * w231743.x ^ (8 : ℕ)) ≤ w231743.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ w231743.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end w943863

theorem w187484 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      ∀ p ∈ R.w361913,
        (R.w120706 p.1).b (R.w654339 X ⊞₂ R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) ≤
            ∑ b, ((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 (v p b)) + w231743.w226739 p.1 * R.w141361 +
              (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ∧
          w231743.w226739 p.1 * R.w141361 - (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ≤
            (R.w120706 p.1).b (R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w809109, hL⟩ := w842991.v431274 hH β₀ A a K₀ Q cH
  obtain ⟨k', w591178, hC⟩ := w541013.w463175 hH 9 1
  obtain ⟨w441057, hU⟩ := w541013.w219536 hH k'
  refine ⟨max (max cF w809109) (max w591178 w441057), fun w402844 hc w908345 w066321 c B => ?_⟩
  have hcF : cF ≤ w402844 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w916902 : w809109 ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w772902 : w591178 ≤ w402844 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : w441057 ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF w402844 hcF w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := hL w402844 w916902 w908345 w066321 c B
  refine ⟨max (max x₁ x₂) 3, fun w231743 R hx v w573381 X w698149 w073787 p hp => ?_⟩
  have hx1 : x₁ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  obtain ⟨w947021, w168412, -, -, hadm, w514966, w243120, -, -, w877104, hcard, w488933⟩ := hx₁ w231743 R hx1
  have hflatten := hx₂ w231743 R hx2 v w573381 X w698149 w073787 p hp
  obtain ⟨hm1, w677183, w094024, w144009, w497236, hsA, w761064, w032394⟩ := w943863.w849280 R hx3 p hp
  haveI := w231743.w107780
  have w512847 : (100 : ℝ) ≤ R.Z := R.w472339
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith
  have w460004 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).w982104
  have w053036 : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : w231743.w246276 ≤ (R.L' p).sc.n := by
    show w231743.w246276 ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (w677183.trans (Nat.le_ceil _))
  have hr : ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (w677183.trans (le_self_pow₀ w081952 (by norm_num)))
  have w528697 : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ w053036) (w243120 p).2.2.1
  have w539763 : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have w944487 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log w944487 (by exact_mod_cast w528697)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ w081952
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) w460004)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans w144009
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have w911673 : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have w077494 : w231743.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (w243120 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ w081952 (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast w460004
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have w854448 : (R.L' p).w874025 (Fin w231743.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold w541013.w874025
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := w541013.w346616.w205903.w037822 (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (w231743.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul w094024 hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 w539763 hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (w231743.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).w820842 9 R.w600635 w231743.w246276 w231743.q R.q' X w698149 := by
    refine ⟨hm1, w677183, w073787, ?_, ?_, ?_, w854448, hadm, w514966, w877104, w077494, (w243120 p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact w094024.trans (le_self_pow₀ w081952 (by norm_num))
    · exact hcard.trans (le_self_pow₀ w081952 (by norm_num))
    · exact w488933.trans (le_self_pow₀ w081952 (by norm_num))
  have w408410 : ∀ b, w354910.w662836 (R.L' p).g w231743.w246276 ((R.L' p).w740982 (v p b)) := fun b => (w573381 p b).2.2.2.1
  have w918993 : ∀ b, (R.L' p).w328791 w231743.w246276 (w231743.w246276 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).w740982 (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, w698407⟩ := (w573381 p b).2.2.2.2
    exact hU (R.L' p) (w541013.v364617.mono hcU (R.w487660 p.1 p.2)) w231743.w246276 (w231743.w246276 / 2) (v p b) f hm1 w677183 hmn hr
      hf1 (w573381 p b).2.2.2.1 hf2 w698407
  have w140042 : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).w740982 (v p b) τ j μ : ℝ) ≤ w231743.w226739 p.1 :=
    fun b τ j μ => w943863.w470335 _ w497236 (w573381 p b).2.2.1 τ j μ
  have w453131 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (w947021 p (R.w600635 k)).nonneg ⟨k, rfl⟩ τ u
  have w886785 : ∀ k τ u, R.S k τ u ≤ (w231743.w246276 : ℝ) / 2 := by
    intro k τ u
    have hsum := w168412 p (R.w600635 k) τ u
    have w660186 : k ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k),
        0 ≤ R.S k' ((R.L' p).w196953 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (w947021 p (R.w600635 k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).w196953 ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) w660186
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.w600635 k' = R.w600635 k),
        R.S k' ((R.L' p).w196953 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).w646443 + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have w858944 : ∀ k τ j, (R.L' p).flat w231743.a₀ (R.S k) τ j ≤ w231743.w246276 := fun k τ j =>
    w943863.w231238 _ (w453131 k)
      (fun τ u => (w886785 k τ u).trans (by linarith [(Nat.cast_nonneg w231743.w246276 : (0 : ℝ) ≤ w231743.w246276)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.w600635 k = R.w600635 k' → ∀ τ j,
      (R.L' p).flat w231743.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat w231743.a₀ (R.S k') τ j = 0 :=
    fun k k' w713276 hb τ j hf => w943863.w146585 _ (w453131 k')
      (fun τ u => (w947021 p (R.w600635 k)).w821279 ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => w713276 (congrArg Subtype.val h))) τ j hf
  have w036682 := hC (R.L' p) (w541013.v364617.mono w772902 (R.w487660 p.1 p.2)) R.w600635 w231743.w246276 w231743.q R.q' X w698149 hframe
    (w231743.w246276 / 2) (fun b => (R.L' p).w740982 (v p b)) (w231743.w226739 p.1) w408410 w918993
    (w943863.w774056 _ (w243120 p).1) (w243120 p).2.1 hr w140042 hsA w761064
    (fun k => (R.L' p).flat w231743.a₀ (R.S k)) w858944 hfdisj
  have hI0 : 0 ≤ (w231743.I : ℝ) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w497236.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have w593734 : (R.w120706 p.1).b
        ((haveI := w231743.w107780
          w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) ⊞₂
          R.w350316 X w698149)
        ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) ≤
        ∑ b, ((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 (v p b)) + w231743.w226739 p.1 * R.w141361 +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := w036682.1
    linarith
  · have w362322 : w231743.w226739 p.1 * R.w141361 - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.w120706 p.1).b (R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) := w036682.2
    linarith

end w920300.w263595

end
