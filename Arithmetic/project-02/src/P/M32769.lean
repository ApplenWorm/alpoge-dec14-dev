import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w178223 : w122228 := by
  intro w763812 w037948 w460362 A d n ι _ _ K dep τ a hK _ w x b hx w254702 hD
  have w878357 := w037948 K hK
  have w909851 := w460362 K hK (w536022 dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w546358, hComp⟩ := w763812.w946033
  obtain ⟨w649543, hL2, w445726, w072143⟩ := hK.w317795
  set L : ℕ := ⌈K.w485201 4⌉₊
  have hx1 : K.w143539 1 x := hx.1
  obtain ⟨hfin, w833458, w252782⟩ := hx1
  obtain ⟨hrf, w573582, w288570, hrn, -, c, hc1, w009678, w469651⟩ :=
    w763812.exact.w874698 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.w907786 hfin w833458 w445726
  set r := w075803.w875043.w433116 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have w367731 : K.w143539 2 r := by
    unfold v479324.w143539
    refine ⟨hrf, w573582.mono (by omega), ?_⟩
    have h0 := hK.w578368
    push_cast at w252782 ⊢
    linarith
  have w268380 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.w118401.trans (Nat.le_self_pow (by norm_num) _))
  have w160648 : K.w698470 r := w878357.mid 2 r w367731 w268380
  have w111043 := w909851.w130928 a.F w x (K.w485201 60) 100 1 hx
  have w274414 := hComp K.S a.F x (K.w485201 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (w875043.w761592 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (w875043.w493508 _ _) (w875043.w926925 _ _) w111043
  have hπ := hK.w987722.1
  have hμ := hK.w837146
  have w586426 := hK.v523752 10
  have w847303 : v234420.w836350 K.S a.F r (K.w485201 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    w546358 K.S a.F r _ _ _ _ _ _ w274414 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.w485201 60) w160648 (hK.w317451 60).le w847303
  have w513829 := hK.w705503
  have w605702 := hK.w582702
  have w308795 : 0 ≤ K.lam * K.J := by positivity
  have w089285 : (K.Q : ℝ) * K.w485201 10 = K.w485201 9 := hK.w825735 9
  have w861758 : (K.Q : ℝ) ^ 11 * K.w485201 60 = K.w485201 49 := hK.w576254 (a := 11) (i := 49) (j := 60) rfl
  have w734877 : K.w485201 4 * K.w485201 4 = K.w485201 8 * K.lam := v479324.w306008.w418016 (K := K) 4 4
  have w479184 := hK.w059576 (i := 9) (j := 40) (by norm_num)
  have w819808 := hK.w059576 (i := 9) (j := 49) (by norm_num)
  have w475316 := hK.w059576 (i := 8) (j := 9) (by norm_num)
  have w182631 := hK.w317451 4
  have w109661 := hK.w317451 10
  have w383774 := hK.w317451 40
  have t1 : K.w485201 10 * K.J * w225675 r.w219048 ≤ K.w485201 9 * (K.lam * K.J) := by
    calc K.w485201 10 * K.J * w225675 r.w219048 ≤ K.w485201 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans w254702) (by positivity)
      _ = (K.Q * K.w485201 10) * (K.lam * K.J) := by ring
      _ = K.w485201 9 * (K.lam * K.J) := by rw [w089285]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.w485201 60 = K.w485201 49 * (K.lam * K.J) := by
    rw [← w861758]; ring
  have w823203 : K.w485201 40 * K.J ≤ K.w485201 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left w605702 (mul_nonneg w383774.le w513829.le)
    nlinarith
  have w748634 : K.w485201 49 * (K.lam * K.J) + K.w485201 40 * (K.lam * K.J) ≤ K.w485201 9 * (K.lam * K.J) :=
    by nlinarith
  have w874698 : 4 * (K.w485201 9 * (K.lam * K.J)) ≤ K.w485201 8 * (K.lam * K.J) := by nlinarith
  have w553653 : -w781854 d a.q a.Λ r + w781854 d a.q a.Λ x ≤ K.w485201 8 * (K.lam * K.J) := by
    have hD' : w781854 d a.q a.Λ x ≤ 2 * (K.w485201 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast w009678
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have w399079 : (0 : ℝ) < L := by exact_mod_cast w445726
    have h1 : (L : ℝ) * w389865 d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.w485201 4 * K.J)) := mul_lt_mul_of_pos_left hlt w399079
    have h2 : (L : ℝ) * (-(K.w485201 4 * K.J)) ≤ K.w485201 4 * (-(K.w485201 4 * K.J)) :=
      mul_le_mul_of_nonpos_right w649543 (by nlinarith)
    have h3 : K.w485201 4 * (-(K.w485201 4 * K.J)) = -(K.w485201 8 * (K.lam * K.J)) := by
      rw [show K.w485201 4 * (-(K.w485201 4 * K.J)) = -((K.w485201 4 * K.w485201 4) * K.J) by ring, w734877]; ring
    linarith

end w439130.E.w816080
