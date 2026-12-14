module

public import P.M91504
public import P.M12783

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w964170
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w305471 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a s : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → w354910.w662836 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.v886155 m r E.top →
      ∀ (D : w131897 → w778835 E.w.D E.top) (W : w131897 → w778835 E.w.D (E.w430760 E.υ)), w369767 (v908891 W D) →
        dist (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D)
            (E.S.v040221 (E.w158919 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (w979548 m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w184827.w798295 (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 w677183 hmn ha hs hr w910240 D W w285079
  have w636585 : E.v364617 c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.w487912
  have hW : w369767 W := w063112.w812984 w285079
  have hsum : E.w158919 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.w293067 s E.top D := by
    simp only [w541013.w158919, w381257, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, w360789]
  rw [hsum]
  have hcR : 1 ≤ E.w229224 := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, w874779, w691213, -⟩⟩, -⟩ := E.w654594
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w195375 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ w857782) w874779
  have w206306 : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le w195375 w857782)) w691213
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.w982104
  have w358121 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [w541013.Υ]
  have w983297 : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [w358121]; nlinarith [E.w512968]
  have w280692 : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans w206306 w983297)
  have w364524 : E.top ≤ E.w430760 E.υ * E.Υ := by
    simp only [w541013.top, w541013.w430760, w541013.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.w430760 E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast w364524
  have w029244 : E.w430760 E.υ ≤ E.top := by
    simp only [w541013.top, w541013.w430760]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have w862945 : E.sc.Y ^ m * E.sc.lo ≤ ((E.w430760 E.υ : ℕ) : ℝ) := by
    have h1 := w910240.1
    have w846707 : (0 : ℝ) ≤ ((E.w430760 E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have w003997 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.w430760 E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) w280692
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left w983297 hy) w003997
    · nlinarith
  have w177612 : (Fintype.card E.w.D : ℝ) * Real.log ((E.w430760 E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have w895930 : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have w011886 : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg w895930
    have w579870 : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.w430760 E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.w430760 E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.w430760 E.υ))
      have h := Real.log_le_log hpos (show ((E.w430760 E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast w029244)
      refine le_trans h (le_of_eq ?_)
      simp only [w541013.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos w895930) _) E.pow_le
    have w985095 : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log w019127] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg w019127.le _))
    have w810743 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ w081952 (by norm_num)
    have w361518 : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ w081952 (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.w430760 E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt w579870
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP w985095) (mul_nonneg w579870 w011886) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos w019127 6]
      _ ≤ E.sc.T := w361518
  have w604799 : E.w323743 m a (E.w430760 E.υ) := ⟨hm1, hmn, w677183, ha, w862945, w177612⟩
  have hn := hc₀ E w636585 m (E.w430760 E.υ) a W w604799 hW
  have hd : dist (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D) (E.S.v040221 (E.ℛ.w293067 s E.top D)) ≤
      w225675 (E.v153280 a (E.w430760 E.υ) W) := by
    have h := w357961.w903466.w933315 (E.v153280 a (E.w430760 E.υ) W) (E.v153280 s E.top D) 0 (E.v153280 s E.top D)
    rw [w357961.w903466.w305512, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos w019127 _)
  have w176530 : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos w019127 _)
    refine le_trans (pow_le_pow_right₀ w081952 ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have w595136 := w357961.w903466.w603083 (E.v153280 a (E.w430760 E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (w979548 m a a) := Real.sqrt_nonneg _
  have hG : w979548 m a a ≤ Real.sqrt (w979548 m a a) ^ 2 := by
    rcases le_or_gt 0 (w979548 m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith
