import P.M48641
import P.M29632
import P.M44105
import P.M04019
import P.M69642
import P.M45441
import P.M41166
import P.M95182
import P.M86432
import P.M36161
import P.M39212
import P.M54562
import P.M35098
import P.M24585
import P.M01621
import P.M63701
import P.M62650
import P.M72865
import P.M88585
import P.M51952
import P.M02258
import P.M93352
import P.M22145
import P.M97999
import P.M10547
import P.M52947
import P.M88122
import P.M11322
import P.M64596
import P.M14770
import P.M17294
import P.M37072
import P.M27266
import P.M55384

noncomputable section
namespace w403962.w816080
open w357961 w439130 w439130.E

private theorem w535349 {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (w513829 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := w513829

private theorem w088454 {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem w595403 {n b C Q : ℕ} {c₀ J t : ℝ} (w619423 : w799988 n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ w799146 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (w799146 J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have w717004 : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have w513829 : 8 * t ^ 2 ≤ J := w535349 (by linarith) w619423.w845750
  have w632629 : 0 ≤ J := by linarith [w619423.w310904]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have w352185 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left w632629 (by norm_num) h12
  have w347549 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left w632629 (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [w799146, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold w227886
      constructor <;> nlinarith
  · have hc : (w799146 J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => w227886 J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((w799146 J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (w799146 J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := w088454 hQ' ht

theorem w787507 {T : w439130.w673368} {s : w560388.w816080} {m : ℕ} (hyp :
    w541061.v724991 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have w078760 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end w403962.w816080
