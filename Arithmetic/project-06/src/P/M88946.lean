import P.M04913
import P.M75430

noncomputable section
namespace w439130.w906888.w487073.w451509
open NumberField Module w439130.V
open w439130.V.w618655 (w767388 Lift)
open w439130.V.v801307 (w094033)
open w439130.V.w618655.v477383.w454415 (w803328 w386268)
open w439130.v262029.w374723.v477383.w079588 (w224220 w977486 w418660 v922809 w476541 w387647)
open w439130.w906888.w487073.w451509.w593024 (w878331)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem w052170 : w542569 := by
  intro w727006 cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : w767388 G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := w803328 σ κ with hμ
  obtain ⟨c₀, w563920, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have w799821 : 0 < k' := by
    have := hG.w188650 (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', w659815, w694965⟩ := wide (v409706 α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn w799821
  set N := card (v409706 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have w553964 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have w265582 : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have w079753 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have w977926 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have w811440 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have w079641 : 2 ≤ G^[2] g := w387647 hG 2
  have w166225 : 3 ≤ G^[3] g := w387647 hG 3
  have w285968 : 4 ≤ G^[4] g := w387647 hG 4
  have lm : m ≤ G^[2] g := (w386268 σ κ).trans (w418660 hG (w224220 (l := 1) hG w079753 l1) w811440)
  have lcs : cs ≤ G^[3] g := v922809 hG lm
  have w649134 : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    w224220 hG (w224220 (l := 5) hG (w224220 (l := 4) hG (w224220 (l := 3) hG (w224220 (l := 2) hG
      (w224220 (l := 1) hG w553964 ln) w265582) la) la') w079753) lE
  have w608645 : c₀ ≤ G^[7] g := w563920.trans (v922809 hG w649134)
  have w524671 : c₀ * k ≤ G^[8] g := w977486 hG w608645 w265582
  have w271016 : W ≤ G^[5] g := w224220 hG (w224220 (l := 4) hG (w977486 (l := 1) hG w079753 w265582) lcs) w079641
  have w599050 : Γ ≤ G^[11] g :=
    w977486 hG (w977486 (l := 3) hG w079641 w553964) (w224220 (l := 10) hG (w224220 (l := 9) hG w524671
      (w977486 (l := 7) hG la' (w224220 (l := 6) hG w271016 l1))) l1)
  have w160015 : G g ≤ G^[1] g := v922809 hG w553964
  have w485511 : k + 1 ≤ G^[1] g := w224220 hG w265582 l1
  have w154919 : G g * (k + 1) ≤ G^[2] g := w977486 hG w160015 w485511
  have w168457 : h ≤ G^[5] g := w224220 hG (w224220 (l := 2) hG (w977486 (l := 1) hG w553964 w553964) w553964) w285968
  have w406914 : W + cs ≤ G^[6] g := w224220 hG w271016 lcs
  have w988597 : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    w224220 hG (w224220 (l := 16) hG (w224220 (l := 15) hG (w224220 (l := 14) hG (w224220 (l := 13) hG
      (w224220 (l := 12) hG (w224220 (l := 11) hG (w224220 (l := 10) hG (w224220 (l := 9) hG w524671 w285968)
        (w977486 (l := 3) hG lE w154919)) (w977486 (l := 6) hG w079641 w271016)) lcs) w265582) w154919)
      (w977486 (l := 7) hG lm w406914)) (w476541 (l := 3) hG lm)) w168457
  have w426998 : k' ≤ G^[18] g :=
    w224220 hG (v922809 (l := 13) hG (w224220 (l := 12) hG w649134 w599050)) w988597
  have w788139 : card (v409706 α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [v409706, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have w275217 : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have w043608 : card (v409706 α β μ) ≤ G^[7] g := by
    rw [w788139]
    exact w224220 hG (w224220 (l := 1) hG lα w977926) (w224220 (l := 6) hG w166225 (w224220 (l := 5) hG lm
      (w977486 (l := 4) hG lm (w977486 (l := 3) hG lm w079641))))
  have w950460 : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [w275217]
    exact w224220 hG w977926 (w224220 (l := 4) hG l1 (w977486 (l := 3) hG lm lm))
  have w900349 : N ≤ G^[19] g :=
    w224220 hG (w224220 (l := 10) hG (w224220 (l := 9) hG (w224220 (l := 8) hG w043608 w950460) ln) w166225) w426998
  have w398274 : G N ≤ G^[20] g := v922809 hG w900349
  have w920646 : G h ≤ G^[6] g := v922809 hG w168457
  have w831488 : 2 * g * (cs + 1) ≤ G' g := hL.le (w977486 (l := 5) hG (w977486 (l := 3) hG w079641 w553964) (w224220 (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (w977486 (l := 21) hG w920646 w398274) (by norm_num)
  have w236921 : 1 ≤ G h := (hG.w188650 h).trans' (by omega)
  have w802957 : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have w953708 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos w802957 (not_lt.1 hle)
    linarith
  have w332859 : (1 : ℝ) ≤ G h := by exact_mod_cast w236921
  have w635183 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have w401770 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos w953708 (by linarith))
  have w653026 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have w318309 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      w635183.le
    rwa [one_div_mul_cancel w635183.ne'] at this
  have w178376 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have w052486 : ρ ≤ ρ' := by nlinarith
  have w732275 : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := w831488
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have w886819 : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have w369139 : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ w369139, mul_min_of_nonneg _ _ w369139]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ w635183, one_mul]
      exact_mod_cast w831488
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left w659815 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' w619423 w225853
  have w632629 : 0 ≤ J := by
    have h1 := ((w727006 F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.w630835)) w401770.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, w734129, w000881⟩ := w878331 w727006 cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl w694965 (by exact_mod_cast w732275)
    w886819 w401770 w653026 w318309 w178376 w052486 hr₀ F J γ' c z τ M hP hγ' w619423 w225853
  exact ⟨H, hH, hhom, fun i => (w734129 i).trans (mul_le_mul_of_nonneg_right hr₀r w632629), w000881⟩

end w439130.w906888.w487073.w451509
