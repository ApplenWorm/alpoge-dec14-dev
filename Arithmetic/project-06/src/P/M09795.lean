import P.M39165
import P.M35996
import P.M34892
import P.M11848

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module
open w439130.v896959 (w168457)
open Fintype (card)

private theorem w594275 {G : ℕ → ℕ} (h : w439130.V.w618655.w767388 G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.w397981 b)
  have hb2 : b ≤ G^[2] b := h.w016201 2 b
  have w098009 : 4 * b ≤ G^[3] b := h.v904578 h4 hb2
  have w809222 : k ≤ G^[3] b := hk.trans (h.w016201 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.v904578 w098009 w809222
  have hG : G (4 * b * k) ≤ G^[5] b := h.v073861 hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.w397981 b)) (by norm_num)
  exact h.v707039 hG h1

private theorem w661882 (F : Type) [Field F] [NumberField F] : w370835 (0 : 𝓞 F) = 0 := by
  simp [w370835, w439130.v023688]

theorem w611347 : w225484 := by
  intro hS G G' hL w560534 ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, w215133⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have w777486 : k ≤ b := by omega
  have hc : 0 < c := by omega
  have w058584 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have w791419 : b ≤ c * k := by rw [w215133]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [w215133]
    exact hL.le (w594275 hL.1 w777486) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M w721173 hz hr hg hM w354958
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, w947525⟩ := hS F
  have w451196 := scale _ w721173
  have w831488 : 1 ≤ w067547 (G' b) F := (w947525 _).1
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [w215133]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have w303204 : J ≤ c * J := by nlinarith
  have w520960 : (k : ℝ) ≤ b := Nat.cast_le.2 w777486
  have w578897 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have w625138 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have w285666 : v088870 Q F ≤ c * J := by
    obtain ⟨-, w125360, hmono⟩ := w947525 Q
    have w295639 := hmono (G' b) (by omega)
    rw [w125360]
    nlinarith
  obtain ⟨p, hp, σ, w729626, hkp, w532567⟩ := w560534 F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) w285666 z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans w058584, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ w168457 ((r i).coeff a) := w439130.v896959.w779849 _
      have h2 : (Q : ℝ) * w168457 ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans w303204)
    (fun j hj => by
      obtain ⟨hg1, w528902, hγ⟩ := hg j hj
      refine ⟨hg1.trans w058584, fun h0 => ?_, div_nonneg w528902 hcpos.le, ?_⟩
      · rw [h0, w661882, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [w625138]
          field_simp
        have e₂ : (g j : ℝ) * (w370835 (z (u j)) / (c * J)) = (g j * (w370835 (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [w625138]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) w303204 w632629.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, w729626, lt_of_le_of_lt w058584 hkp, fun P hP =>
    w532567 P (w439130.w966260.Core.w744572 p _ n w058584 hcpos _ _ γ _ s hP)⟩

end w439130.w906888.w487073.w451509
