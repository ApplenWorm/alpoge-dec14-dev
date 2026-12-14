module

public import P.M48638

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w798822

open w357961 w357961.w226869 w903466

variable {K : Type} [Field K] (A : w058570 K) {I : Finset v642603} (Y : ℕ → v973332 v642603) (n : ℕ)

def w906078 (w : Fin (n + 1) → ℝ) : List (v973332 v642603 × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem v090713 (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem w777728 (w : Fin (n + 1) → ℝ) : ∀ p ∈ w906078 Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem w903691 (hon : ∀ i, (Y i).w662836 I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : w767388 I (w906078 Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem w077044 (w : Fin (n + 1) → ℝ) (r : ℝ) :
    w943242 I (w906078 Y n w) r = ∑ k, if r ≤ w536605 I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [w943242, w906078, List.map_ofFn, List.sum_ofFn]
  rfl

theorem w024908 (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    w943242 I (w906078 Y n (w + v)) r = w943242 I (w906078 Y n w) r + w943242 I (w906078 Y n v) r := by
  rw [w077044, w077044, w077044, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem w218429 (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    w943242 I (w906078 Y n fun k => c * w k) r = c * w943242 I (w906078 Y n w) r := by
  rw [w077044, w077044, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem w739894 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ w943242 I (w906078 Y n w) r := by
  rw [w077044]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem w837656 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    w943242 I (w906078 Y n w) r ≤ ∑ k, w k := by
  rw [w077044]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem w423185 (w : Fin (n + 1) → ℝ) :
    Measurable fun r => w943242 I (w906078 Y n w) r := by
  simp_rw [w077044]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem w651630 {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (w573381 : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => w943242 I (w906078 Y n w) r * w943242 I (w906078 Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((w423185 w).mul (w423185 v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w739894 hw r) (w739894 w573381 r))]
  exact mul_le_mul (w837656 hw r) (w837656 w573381 r) (w739894 w573381 r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def w374596 (w : Fin (n + 1) → ℝ) : A.M.F := A.F (w321324 (w906078 Y n w))

variable {Y n}

theorem w145029 (hon : ∀ i, (Y i).w662836 I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (w573381 : ∀ k, 0 ≤ v k) : w530770 (w374596 A Y n w) (w374596 A Y n v) =
      ∫ r in Ioc 0 (w536605 I (w253013 I)), w943242 I (w906078 Y n w) r * w943242 I (w906078 Y n v) r :=
  w281029 A (v090713 anti) (w903691 hon anti hw) (w903691 hon anti w573381) (w777728 w)
    (w777728 v)

theorem w033736 (hon : ∀ i, (Y i).w662836 I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (w573381 : ∀ k, 0 ≤ v k) :
    w530770 (w374596 A Y n u) (w374596 A Y n (w + v)) = w530770 (w374596 A Y n u) (w374596 A Y n w) + w530770 (w374596 A Y n u) (w374596 A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (w573381 k)
  rw [w145029 A hon anti hu hwv, w145029 A hon anti hu hw, w145029 A hon anti hu w573381,
    ← integral_add (w651630 hu hw _) (w651630 hu w573381 _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [w024908, mul_add]

theorem w775989 (hon : ∀ i, (Y i).w662836 I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    w530770 (w374596 A Y n u) (w374596 A Y n fun k => c * w k) = c * w530770 (w374596 A Y n u) (w374596 A Y n w) := by
  have w351557 : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [w145029 A hon anti hu w351557, w145029 A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [w218429]
  ring

theorem w034065 {X : Type*} [MetricSpace X] [w903466 X] (x : X) : 0 ≤ w225675 x := by
  unfold w225675; exact dist_nonneg

theorem w852883 {X : Type*} [MetricSpace X] [w903466 X] (p : X) : w530770 0 p = 0 := by
  rw [w044525, w948216]

theorem w440328 (hon : ∀ i, (Y i).w662836 I) (anti : Antitone Y) (w006465 : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, w062227 𝒦 ∧ ∀ i, A.F (w142571.F (Y i)) ∈ 𝒦 := by
  have w348238 : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      w374596 A Y n w ⊞₂ w374596 A Y n v = w374596 A Y n (w + v) := by
    intro w v hw w573381
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (w573381 k)
    have w570905 := w033736 A hon anti hwv hw w573381
    have w707107 := w033736 A hon anti hw hw w573381
    have w668351 := w033736 A hon anti w573381 hw w573381
    have c₁ := w044525 (w374596 A Y n (w + v)) (w374596 A Y n w)
    have c₂ := w044525 (w374596 A Y n (w + v)) (w374596 A Y n v)
    have c₃ := w044525 (w374596 A Y n v) (w374596 A Y n w)
    have hsq : w225675 (w374596 A Y n w ⊞₂ w374596 A Y n v) ^ 2 =
        w530770 (w374596 A Y n (w + v)) (w374596 A Y n w) + w530770 (w374596 A Y n (w + v)) (w374596 A Y n v) := by
      rw [w909958, ← w206583, ← w206583]
      linarith
    have hn : w225675 (w374596 A Y n (w + v)) ^ 2 = w225675 (w374596 A Y n w ⊞₂ w374596 A Y n v) ^ 2 := by
      rw [← w206583, w570905, hsq]
    exact (w966426 ((sq_eq_sq₀ (w034065 _) (w034065 _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = w374596 A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, w620398 ?_ ?_⟩
    · rw [w852883, w852883]
    · rw [w852883, w145029 A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [w077044]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, w620398 ?_ ?_⟩
    · rw [w126598, w044525, w126598, w126598, w775989 A hon anti hw hw a]
    · rw [w775989 A hon anti haw hw a, w044525, w775989 A hon anti hw hw a, w126598,
        w775989 A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, w573381, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (w573381 k), w348238 hw w573381⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, w573381, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [w348238 hw w573381]
    exact w033736 A hon anti hu hw w573381
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have w245841 : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (w006465 i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, w943242 I [(Y i, 1)] r = w943242 I (w906078 Y n (Pi.single k 1)) r := by
      intro r
      rw [w077044, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), w245841]
      simp [w943242]
    have hg : w767388 I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := v090713 anti
    have hg' := w903691 hon anti he
    rw [w392530]
    unfold w374596
    apply w620398
    · rw [w281029 A hS hg hg hm hm, w281029 A hS hg hg' hm (w777728 _)]
      simp_rw [hl]
    · rw [w281029 A hS hg' hg' (w777728 _) (w777728 _), w281029 A hS hg hg' hm (w777728 _)]
      simp_rw [hl]

end w920300.v173046.w798822
