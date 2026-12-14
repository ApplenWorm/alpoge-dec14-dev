module

public import P.M42445
import P.M82397

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.v517067
open v556251
variable {T : v556251} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def w982453 (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.w857491 (-a) (T.o.pow ι)) ((fun b => T.w857491 (-b) (A b)) '' Set.Iic c)

theorem w639113 {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (w982453 A a c) ↔ T.w857491 (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.w857491 (-b) (A b) ≤ U := by
  simp only [w982453, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem w673199 (hA : ∀ b, T.v229830 (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.w857491 (-d) (T.o.pow ι) ∈ upperBounds (w982453 A a c) :=
  w639113.2 ⟨w884251 (neg_le_neg ha) w909028, fun b hb =>
    ((w369498 _ (hA b).1 w909028).2 (hA b).2.1).trans (w884251 (neg_le_neg (hb.trans hc)) w909028)⟩

theorem w881005 (hA : ∀ b, T.v229830 (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (w982453 A a c) N := by
  refine v482028 ?_ (Set.mem_insert _ _) (w366062 _ (T.w217317 ι))
    (w673199 hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [w388190 _, T.w647272 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem v253344 (hN : ∀ c, IsLUB (w982453 A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem w582841 (hA : ∀ b, T.v229830 (A b)) (hN : ∀ c, IsLUB (w982453 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.v857391 (A y)) ≤ T.rel (N y) (N x) := by
  rw [← w407204 (hA y) (sub_nonneg.2 h), ← w158477 (hA y) (sub_nonneg.2 h),
    ← w530617 (-y) (hA y).1 (w388190 _), w025931, show -y + (y - x) = -x by ring]
  exact (T.w473026 ((w639113.1 (hN y).1).2 y le_rfl) _).trans
    (T.w895721 _ ((hN x).2 (w673199 hA hx le_rfl)))

theorem w073070 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (w982453 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.v857391 (A x)) := by
  obtain ⟨h₁, h₂⟩ := w639113.1 (hN x).1
  have le : N y ≤ N x ⊔ T.w857491 (-y) (A x) := by
    refine (hN y).2 (w639113.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((w369498 _ (hA b).1 (hA x).1).2 (anti hbx)).trans (w884251 (neg_le_neg hb) (hA x).1))
  rw [← w407204 (hA x) (sub_nonneg.2 h), ← w530617 (-y) (hA x).1 (T.w647272 _ _ (hA x).1),
    ← w571527 _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.w473026 le _).trans ((T.w190774 _ _).trans_le (T.w895721 _ (h₂ x le_rfl)))

theorem w901977 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A) : Antitone fun b => T.v857391 (A b) :=
  fun x _ h => w332222 (hA x).2.1 (anti h) zero_le_one

theorem w196572 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (w982453 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.tow738040.w907786 (N c) = a * Fintype.card ι + ∫ b in a..c, T.v857391 (A b) := by
  have start : N a = T.w857491 (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (w673199 hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := w658641 (V := fun c => T.tow738040.w907786 (N c)) (w901977 hA anti) hc
    fun x y hx h => by
      have h₁ := w582841 hA hN hx h
      have h₂ := w073070 hA anti hN h
      rw [w623840 (hL y) (hL x) (v253344 hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (w775045 (hL y) (hL x) (v253344 hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, w823448 _ (T.w217317 ι), w738040.w464316] at main
  linarith
end Window

theorem w266065 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem w891668 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.w857491 (-a) (T.o.pow ι)) (Set.range fun b => T.w857491 (-b) (A b))) M ∧
      T.tow738040.w907786 M = ∫ b in Set.Ioi a, (T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using w881005 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, w907786⟩ := w460113 (a := fun j : ℕ => N j) (fun j => hL j)
    ((v253344 hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [w196572 hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (w901977 hA anti).intervalIntegrable step.intervalIntegrable, w266065 ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, w907786⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((w639113.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem w817543 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.w171192 (Set.range fun b => T.w857491 (-b) (A b)) n ∧
      T.tow738040.w907786 n = ∫ b, (T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM w907786 using fun k : ℕ => w891668 hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.w857491 (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have w517091 : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(w884251 (Nat.cast_le.2 h) w909028).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, w700060, w151938⟩ := w272480 hL w517091 (lim.congr fun k => (w907786 k).symm)
  refine ⟨n, hn, ⟨T.w455080 ι hn, Set.forall_mem_range.2 fun b => w700060.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => w733473 (T.w455080 ι hn) hB fun k => (w700060.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, w151938⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end w357961.v517067
