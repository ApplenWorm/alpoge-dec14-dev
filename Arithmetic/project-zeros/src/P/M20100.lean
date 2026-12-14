module

public import P.M48366
public import P.M04396
public import P.M08298
public import P.M67785
public import P.M11926
public import P.M43979
public import P.M54249
public import P.M42848
public import P.M34013

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w184827

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

theorem w631603 {sc : w816080} (hT : w841544 sc) {w219439 : ℝ} (w285842 : 1 ≤ w219439) (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * v670591 sc 2 * w219439 ≤ w729643 sc ^ 2 / 4 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have e2 : v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold v670591; norm_num
  have w915672 : w729643 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold w729643 v670591
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num [ha])
  have hmul : v670591 sc 2 * w219439 ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add w404670]
    exact mul_le_mul_of_nonneg_left w682156 (by positivity)
  have w626904 : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add w404670]; ring_nf
  have w553500 : 0 ≤ sc.T ^ a := by positivity
  rw [w915672, hsplit]
  have hk := mul_le_mul_of_nonneg_left (w626904.trans hb) w553500
  calc 1 / sc.T + 20 * v670591 sc 2 * w219439 = 1 / sc.T + 20 * (v670591 sc 2 * w219439) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end w920300.w648824.w184827

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w513065 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {w219439 : ℝ} (w285842 : 1 ≤ w219439)
    (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, w081091 sc.n (p α) (p α) ≤ w219439 ^ 2) (w591310 : ∀ α, w081091 sc.n (p' α) (p' α) ≤ w219439 ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (w908310 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (w202878 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (w221092 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧
        Nonempty (w.w514595 sc (Q α) (p' α)))
    (v : w889322 w (∀ α, ZMod (q α))) (w573381 : w974681 sc p v lo U δ)
    (w865778 : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {w791557 : ∀ α, w551197 w sc (D α) (p' α)} (w441292 : ∀ α, w464626 (w791557 α))
    (hle : Le w961946 v (w889322.v361912 fun α => (w791557 α).tow889322) (δ' * √(Fintype.card σ))) (w245098 : v974137 v S Λ e₀)
    {w890194 : ∀ α, w551197 w sc (q' α) (p α)} (w637320 : ∀ α, w464626 (w890194 α)) :
    w974681 sc p (v243971 1 q' v) lo (U - 10 * Real.log sc.T) (δ + w729643 sc) ∧
      ∀ X : w131897 → ∀ α, ZMod (q' α), w369767 X →
        dist ((v243971 1 q' v).Y X) ((w889322.v361912 fun α => (w890194 α).tow889322).Y X) ^ 2 ≤
          (√(∑ α, w081091 sc.n (p' α) (p' α)) +
              ((δ' + w729643 sc) * √(Fintype.card σ) + e₀ +
                Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, w081091 sc.n (p α) (p α) + 20 * (δ + w729643 sc) * Fintype.card σ * w219439 := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w402867 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := w202878 α
    have h2 := w221092 α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) w216720
    linarith
  have w239113 : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : w974681 sc p (v243971 1 q' v) lo (U - 10 * Real.log sc.T) (δ + v670591 sc 2) :=
    w584892 hT hσ hU w402867 w908310 v w239113 w573381
  have w305417 : v670591 sc 2 ≤ w729643 sc := by
    unfold w729643 v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hA2 : w974681 sc p (v243971 1 q' v) lo (U - 10 * Real.log sc.T) (δ + w729643 sc) := by
    intro Q' _ h1 h2 J
    exact w879698 (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := w184827.w825582 hT hσ w285842 w682156 w591310 w202878 w221092 v w865778 w441292 hle w245098 hX
  have w740289 : ∀ X : w131897 → ∀ α, ZMod (q' α), w369767 X → w225675 ((v243971 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => w184827.w360730 v w865778 hX
  have w772288 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := w402867 α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) w216720
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have w319285 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have w275744 : ∀ α, w.w514595 sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ w319285 α).1
  have hip := w095547 hT hσ w285842 w682156 hgp hgp (v243971 1 q' v) hA1 w740289 w772288 hQl w869645 w275744 w275744 w637320 hX
  have hXs := (w834876 (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (w890194 α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(w890194 α).tow889322.fix _ (hXs.1 α), (w890194 α).tow889322.mean _ (hXs.1 α)⟩
  have hZ2 : w225675 ((w889322.v361912 fun α => (w890194 α).tow889322).Y X) ^ 2 = ∑ α, w225675 ((w890194 α).Y fun o => X o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w662499.w448256 hXs.2 mZ mZ
  have w410157 : ∀ α, w225675 ((w890194 α).Y fun o => X o α) ^ 2 ≤ w081091 sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (w637320 α).w803044 _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have w512847 : w225675 ((w889322.v361912 fun α => (w890194 α).tow889322).Y X) ^ 2 ≤
      ∑ α, w081091 sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => w410157 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w482615 := w184827.w631603 hT w285842 w682156
  have w595136 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt w595136
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * v670591 sc 2 * w219439 * Fintype.card σ ≤
      w729643 sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right w482615 w595136
    linarith
  have hd := w903466.v758105 ((v243971 1 q' v).Y X) ((w889322.v361912 fun α => (w890194 α).tow889322).Y X)
  have ha0 := w603083 ((v243971 1 q' v).Y X)
  set a := w225675 ((v243971 1 q' v).Y X) with ha
  set A' := √(∑ α, w081091 sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + w729643 sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := w729643 sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ w729643 sc := by unfold w729643 v670591; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have w057948 : 0 ≤ A' + d₀ := ha0.trans hn
  have w911673 : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg w057948 hs0]
  have h7 : s ^ 2 = w729643 sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have w376869 : (δ' + w729643 sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [w376869]
  rw [hd]
  linarith [h2, w512847, hip, h5, w911673, h7]

end w920300.w648824
