import P.M23736
import P.M48802
import P.M52151
import P.M08198
import P.M00024

namespace w439130.w276051.w031391
open w439130.w611278 w439130.w611278.w681870 w439130.w611278.v274497 w439130.V.w618655 w439130.w276051.w991617 w439130.w276051.w524217 w439130.w276051.w306826
open w595962 w595962.v274497 NumberField Module
open scoped Nat

open w215278 in
theorem w519636 : v274497.w997902 := ⟨v075138, w539467, w802620, w674331, w158682, v890808,
  w537401, w096544, w925483, w366587, w026205, w562150, _, _, w395789.w997868⟩

private theorem w564298 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem w930380 (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : w202749 G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.w191294 M₀
  have h := (w253638 G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.w499241 L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := w564298 L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem w230112 {H M₀ C : ℕ → ℕ} (h : w767388 H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((w821764 (fun G => (M₀ G)!) C g d + 7) * w821764 (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : w100696 (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold w100696
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
      | apply h.v049081
  have hc : w821764 (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : w195221 (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold w195221
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w061715 h hM
        | apply h.v904578 | apply h.v435866
    unfold w821764
    generalize w195221 _ _ = M at hL
    have hD : d * w933826 (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold w933826
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v904578 | apply h.v049081
        | apply h.v435866
    unfold w470793 w814108.w540565
    generalize d * w933826 (8 * g) 1 M = D at hD
    generalize w100696 (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w061715 h hC
      | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866
  generalize w821764 _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w010257 {K : Type} [Field K] [NumberField K] {A : w611278.w864268 K} {m H H'}
    (h : w716735 K A m H) (le : H ≤ H') : w716735 K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem w391896 (w305471 : w111287) (cover : w727392) : w058013 fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H w050415
  refine w010257 (w305471 _ (cover w519636.w158682 _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) w930380)
      K A S good m hm H w050415) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((w962531 (m := 24) (by omega) (w230112 (M₀ := fun G => ack 9 (G + 5)) (w660315 (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (w412452 (m := 23) (by omega) t))
      (w412452 (m := 23) (by omega)) _ _) (by omega)).trans (w120644 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (w564298 K)

theorem w340088 (w305471 : w058013 fun g d => ack 26 (g + d + 5)) :
    w842146 fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine w010257 (w305471 K A S good m hm _ (w395789.w637567 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (w564298 K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end w439130.w276051.w031391

namespace w630365
open NumberField Module w864268 w439130.w611278.v274497 w439130.w276051.w031391

def w096154 (c : ℕ → ℕ → ℕ) : Prop := w990715 c fun {K _ A} P q C => A.v931964 ≠ 0 → IsDense (w324889 P) →
  1 ≤ C * q ∧ ∀ m, m.v703907 → w716735 K A.w914125 m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem w506062 {c C : ℕ → ℕ → ℕ} (w757149 : w893907 c) (h : w842146 C) :
    w096154 fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := w757149 K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.v931964 (finrank ℚ K))
  refine ⟨?_, fun f hf => w010257 (h K A.w914125 S (fun w hw => (good w hw).w914125) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.v931964 _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.v931964 (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end w630365
