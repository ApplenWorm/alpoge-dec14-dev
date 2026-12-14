import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w153885)
open w439130.E.w816080 (v987712)

namespace w224037

variable {𝒜 : Type}

def w063006 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem w083827 (u : ℕ) : w446596 (w063006 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [w063006, Pi.add_apply]
    ring
  · funext α
    simp [w063006]

theorem w302629 [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    w673423 (w063006 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨w083827 u, fun _ v => ?_⟩
  simp only [v489398, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w063006,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem w469701 {β : Type} [Fintype β] {V : β → v936915} {w : β → ℝ} {I : Finset v642603}
    (h : w153885 V w I) : w931289 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, w883264])⟩

end w224037

open w224037 in
theorem w732355 : w053869 := by
  intro w411657 w929565 w475736 w666226 finish A n L hL 𝒜 _ _ z z₁ w a u D c w112801 hu hz hlift
    Z w512847
  obtain ⟨-, -, -, -, -, -, -, w101481, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    w875376, -, -, -, w072029⟩ := w439130.E.w730737
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w462571 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast w112801.card
  have w354342 : Real.exp (-L.x) ≤ Real.exp (n * L.S.w794754 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.w987722.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have w300820 := hL.w987722.2.2.1
  have w132578 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have w595136 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.w794754 - L.x)).le
  have w740289 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) :=
          mul_le_mul h1 w354342 (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := w300820
  have w949001 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := by
    refine le_trans ?_ w300820
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have w513829 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold w140411.h; positivity
  have hε : 0 ≤ L.ε := by unfold w140411.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.w456622.2.2.1
  obtain ⟨V, I, -, hV⟩ := w101481 (∅ : Finset v642603) z₂
  have hVc : w931289 V z₂ 0 := w469701 hV
  obtain ⟨y, hy, w176903⟩ := hlift V hVc
  have w046396 := w666226 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : v987712 (fun v α => v (.inl α) + u * v (.inr α)) V = v987712 (w063006 u) V := rfl
  rw [happ] at w046396
  obtain ⟨g, hg⟩ := w072029 _ Z z _ 0 w046396 w512847
  have hoff : w932892 (w060389 g (v987712 (w063006 u) V)) Z L.π := by
    unfold w932892 at hg ⊢
    linarith
  have w887369 : L.S.w889322 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (w475736 V z₂ L.x hVc).1 L.S w112801.w641148 P hP
    exact ⟨E, w875376 _ V E _ _ hE w949001⟩
  have hrep : L.S.w710721 V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (w411657 L.S).mono w176903 le_rfl fun P hP hq => ?_
    exact (w929565 L.S P V _ a y _ _ hP hq).w305471 y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.w987722.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', w207418⟩ :=
    finish L hL V Z (w063006 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep w887369 (fun α => hVc.1 α) hoff (w302629 u w)
    (by have := w112801.card; rw [Fintype.card_sum] at this; omega) w112801.sum
  refine ⟨y', hy', (w411657 L.S).mono w207418 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (w929565 L.S P Z _ a y' _ _ hP hq).w305471 y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end w439130.w906888.w682013.v992012
