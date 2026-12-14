import P.M35447
import P.M50120
import P.M32220

noncomputable section

namespace w439130.w902588.w647378.w552940

open w439130.w902588

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [w030724 K L]

theorem w488510 (P : w877358 K L) {z : L} (hz : P.v121985 z = 1) : z ≠ 0 := by
  intro h
  rw [h, w877358.v511322] at hz
  exact absurd hz (by norm_num)

theorem v767216 (hL : w325526) (P : w877358 K L) : P.val (0 : L) = 0 := by
  simpa using P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (0 : K)

theorem w422358 (hL : w325526) (P : w877358 K L) (z : L) (n : ℕ) : P.v706487 z 0 n = 0 := by
  induction n with
  | zero => simp [w877358.v706487]
  | succ n ih => simp [w877358.v706487, ih, v767216 hL P]

theorem w235626 (hL : w325526) (P : w877358 K L) (z : L) (i : ℤ) : P.v010477 z i 0 = 0 := by
  unfold w877358.v010477
  split_ifs
  · rfl
  · rw [w422358 hL P, v767216 hL P]

theorem w362696 (hL : w325526) (P : w877358 K L) {z : L} (hz : P.v121985 z = 1) (f : L) (n : ℕ) :
    P.v494659 0 (P.v706487 z f n) := by
  have w333658 := w488510 P hz
  induction n with
  | zero =>
    change P.v494659 0 (f * z ^ (-(P.v121985 f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.w633397 K L P _ _ hf (zpow_ne_zero _ w333658), P.w674486 hL.w633397 w333658, hz]
      omega
  | succ n ih =>
    change P.v494659 0 ((P.v706487 z f n - algebraMap K L (P.val (P.v706487 z f n))) / z)
    by_cases h0 : P.v706487 z f n - algebraMap K L (P.val (P.v706487 z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.w086193 hL.w701526 ih).resolve_left h0
      right
      rw [P.w620740 hL.w633397 h0 w333658, hz]
      omega

theorem w104813 (P : w877358 K L) {z : L} (hz : P.v121985 z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.v121985 f) (P.v121985 f + n),
      algebraMap K L (P.v010477 z l f) * z ^ l) + z ^ (P.v121985 f + n) * P.v706487 z f n := by
  have w333658 := w488510 P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, w877358.v706487]
    rw [mul_left_comm, ← zpow_add₀ w333658, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.v121985 f) (P.v121985 f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.v121985 f + n) (Finset.Ico (P.v121985 f) (P.v121985 f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.v010477 z (P.v121985 f + n) f = P.val (P.v706487 z f n) := by
      unfold w877358.v010477
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.v706487 z f (n + 1) * z = P.v706487 z f n - algebraMap K L (P.val (P.v706487 z f n)) :=
      div_mul_cancel₀ _ w333658
    have key : z ^ (P.v121985 f + n) * P.v706487 z f n = algebraMap K L (P.val (P.v706487 z f n)) *
        z ^ (P.v121985 f + n) + z ^ (P.v121985 f + ((n + 1 : ℕ) : ℤ)) * P.v706487 z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ w333658]
      linear_combination (-(z ^ (P.v121985 f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem w990904 (hL : w325526) (P : w877358 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : w076961 b a) {z w : L} (hz : P.v121985 z = 1) (hw : P.v121985 w = 1) (ha : P.v494659 0 (a z)) :
    P.v494659 0 (a w) := by
  have h1 := (hL.w078483 K L P z a b hz hab).1.mpr ((hL.w130204 K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.w130204 K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.w130204 K L P _).mp (h1 w hw')

theorem w007175 (hL : w325526) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : w877358 K L)
    {z : L} (hz : P.v121985 z = 1) : P.v494659 (2 * P.v121985 (X.D z)) q := by
  have hq' : q ∈ w169090 K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.w335429 K L _ q).mp hq' P
  have hK := hL.w381394 K L X P z hz
  convert h using 1
  simp [hK]

theorem w032015 (hL : w325526) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : w877358 K L) {z : L} (hz : P.v121985 z = 1) (ha : P.v494659 0 (a z)) :
    X.v163401 P (q * a z / X.D z) = 0 := by
  have hD := X.w489988 hL.w041664 hL.w348956 hL.w302471 P hz
  have hK := hL.w381394 K L X P z hz
  apply hL.w921809 K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.v494659 (-P.v121985 (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.w926864 hL.w633397 hD).symm)
  have h1 := P.w058150 hL.w633397 (P.w058150 hL.w633397 (w007175 hL X hq P hz) ha) hi
  exact P.w826404 (by omega) h1

theorem w517896 (hL : w325526) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : w076961 b a) {q : L} (hq : q ∈ X.R 2 0) (P : w877358 K L) {z w : L} (hz : P.v121985 z = 1)
    (hw : P.v121985 w = 1) : X.v163401 P (q * a z / X.D z) = X.v163401 P (q * a w / X.D w) := by
  have hDz := X.w489988 hL.w041664 hL.w348956 hL.w302471 P hz
  have w188873 := X.w489988 hL.w041664 hL.w348956 hL.w302471 P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have w982584 : w076961 b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have w252856 : P.v494659 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ w188873, sub_self])
  have h0 := w032015 hL X δ hq P hz (w990904 hL P b δ w982584 hw hz w252856)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.w848692 K L X P _ _ 0).1, h0, add_zero]

theorem w865025 (hL : w325526) (P : w877358 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : w076961 b a) {z : L} (hz : P.v121985 z = 1) {e : ℤ} (w333658 : a z ≠ 0) (he : P.v121985 (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.v121985 f ≠ 0) :
    a f ≠ 0 ∧ P.v121985 (a f) = P.v121985 f - 1 - e := by
  have hch : CharZero K := w030724.w734117 (F := L)
  have hD := (hL.w078483 K L P z a b hz hab).2 f
  have hfc : ∀ i < P.v121985 f, P.v010477 z i f = 0 := fun i hi => by
    simp [w877358.v010477, hi]
  have w800715 : ∀ i < P.v121985 f - 1 - e, P.v010477 z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.v010477 z (P.v121985 f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.v121985 f - 1 - e + 1 - P.v121985 f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.v121985 f - 1 - e - -e + 1 = P.v121985 f by ring]
    have h1 := (hL.w604795 K L P z (a z) hz w333658).2
    have h2 := (hL.w604795 K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, w235626 hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.w604795 K L P z (a f) hz haf
  rcases lt_trichotomy (P.v121985 (a f)) (P.v121985 f - 1 - e) with h | h | h
  · exact absurd (w800715 _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem w927801 (hL : w325526) (P : w877358 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : w076961 b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.v494659 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.v121985 z = 1) : P.v494659 0 (a z) := by
  by_contra H
  have w333658 : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.v121985 (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.v121985 (a z) with w878028
  have he : P.v121985 (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have w472461 : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.v121985 f := fun f hf h0 => (hR f hf).resolve_left h0
  have w157548 : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.v121985 f = N → (e + 1) ∣ P.v121985 f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases w595136 : N = 0
      · rw [hN, w595136]
        exact dvd_zero _
      have ⟨haf, w459547⟩ := w865025 hL P b a hab hz w333658 he he1 h0 (by omega)
      have hpos := w472461 _ (hA f hf) haf
      have h1 := ih (P.v121985 (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.v121985 f = P.v121985 (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, w482536⟩ := hfr z
  have hz' := w488510 P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [w482536, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [w482536, h, zero_div])
  have h1 := w157548 _ u hu hu0 (Int.toNat_of_nonneg (w472461 u hu hu0)).symm
  have h2 := w157548 _ s hs hs0 (Int.toNat_of_nonneg (w472461 s hs hs0)).symm
  have h3 : P.v121985 z = P.v121985 u - P.v121985 s := by rw [w482536, P.w620740 hL.w633397 hu0 hs0]
  have h4 : (e + 1) ∣ P.v121985 z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end w439130.w902588.w647378.w552940
