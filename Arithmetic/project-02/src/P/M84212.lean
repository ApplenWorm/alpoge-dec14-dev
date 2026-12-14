import P.M87277
import P.M94220

namespace w439130.w902588.Height

open scoped Classical

namespace w854912

variable {L : Type} [Field L] (S : w753444 L)

noncomputable def w702736 (i : S.ι) : v211053 L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.w426872 i

theorem w845232 (hC : w325526) (hM : w792033) (i : S.ι) (P : w877358 L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.v121985 (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = w702736 S i P := by
  obtain ⟨h0, w472461⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.w674486 hC.w633397 h0, w472461]
  simp [w702736]
  ring

theorem w536297 (hM : w792033) (i : S.ι) : ∀ P ∈ (S.w426872 i).support, S.w426872 i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem w302992 (hM : w792033) {δ : S.w931005} (hδ : δ ∈ S.v259673) : δ.2 ∈ (S.w426872 δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem w511120 (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ w169090 L (w702736 S i))
    (hnd : ∀ δ ∈ S.v259673, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.w224517 δ).2.val (y (S.w224517 δ).1 * S.gen (S.w224517 δ) ^ (3 : ℤ))) : y ∈ S.w380327 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, w702736] using hy i, hnd⟩

theorem w632664 (hC : w325526) (hM : w792033) (i : S.ι) (hi : 0 < S.d i) (B : v211053 L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (w259668 : B.v957260 ≤ (S.w426872 i).v957260 + 1) (c : w877358 L (S.K i) → L) :
    ∃ f ∈ w169090 L (w702736 S i), ∀ P ∈ B.support, P.v494659 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  w873772 hC (w702736 S i) B hB (by
    have hK := hC.w350606 L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).v957260 + (S.w426872 i).v957260 := v211053.w763942 _ _
    rw [w702736, v211053.w670036, v211053.w763942, v211053.w276862, v211053.w276862]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => w845232 S hC hM i P) c

theorem w776098 (hC : w325526) (hM : w792033) (hS : S.w252693) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.w380327 3 0, (∀ i (P : w877358 L (S.K i)), P.v494659 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.v259673, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.w224517 δ).2.val (y (S.w224517 δ).1 * S.gen (S.w224517 δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : w877358 L (S.K j), P.v121985 (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, w925635⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := w211205 hC (w702736 S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).v957260 + (S.w426872 j).v957260 := v211053.w763942 _ _
    rw [w702736, v211053.w763942, v211053.w276862, v211053.w276862]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have w573381 : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ w169090 L (w702736 S i) ∧ ∀ P ∈ (S.w426872 i).support,
      P.v494659 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.w224517 ⟨i, P⟩).2.val (z (S.w224517 ⟨i, P⟩).1 * S.gen (S.w224517 ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := w632664 S hC hM i hi (S.w426872 i) (w536297 S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using w573381
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have w639755 : ∀ i, y i ∈ w169090 L (w702736 S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have w931535 : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.v259673, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.w224517 δ).2.val (y (S.w224517 δ).1 * S.gen (S.w224517 δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have w339905 : ¬ 0 < S.d (S.w224517 δ).1 := fun h => by have := (w925635 δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (w302992 S hM hδ)).2
      simp only [y, hi, w339905, ↓reduceIte]
      rw [this]
      norm_num
    · have w441784 : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have w339905 : 0 < S.d (S.w224517 δ).1 := (w925635 δ hδ).mp w441784
      have := ((hf _ w339905).2 _ (w302992 S hM (S.w093545.mpr hδ))).2
      simp only [y, hi, w339905, ↓reduceIte]
      rw [this, S.w460929]
      norm_num
  refine ⟨y, w511120 S y w639755 hnd, fun i P => w088452 hC (w639755 i) (w845232 S hC hM i P).2, hnd,
    w931535 ▸ hs0, fun P => ?_⟩
  rw [w931535, hC.w633397 L (S.K j) P _ _ hs0 (w845232 S hC hM j P).1, hsP, (w845232 S hC hM j P).2]
  ring

end w854912

open w854912 in
theorem w888946 : w016340 := by
  intro hC hM L _ S hS β
  obtain ⟨hd, w925635⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases w055743 : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := w776098 S hC hM ⟨hd, w925635⟩ β.1 w055743
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.v259673
  · have hj : S.d (S.w224517 β).1 = 0 := by
      have h2 := w925635 β hn
      have := (hd (S.w224517 β).1).1
      by_contra h
      exact w055743 (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := w776098 S hC hM ⟨hd, w925635⟩ _ hj
    have w713276 : (S.w224517 β).2.val (y (S.w224517 β).1 * S.gen (S.w224517 β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.w224517 β).2
      have h0 : y (S.w224517 β).1 * S.gen (S.w224517 β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (w845232 S hC hM _ (S.w224517 β).2).1
      exact ((S.w224517 β).2.v385516 hC h0 (Or.inr hp.ge)).mpr hp
    have w107972 : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using w713276
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => w107972 (by rw [h]; exact v767216 hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.v385516 hC h0 (hreg β.1 β.2)).mp w107972⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm w055743)
  have w814361 : S.w426872 β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : v211053 L (S.K β.1) := S.w426872 β.1 + Finsupp.single β.2 1 with w332491
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases w487440 : P = β.2
    · subst w487440
      simp [w332491, w814361]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [w332491, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm w487440, ↓reduceIte,
        add_zero] at hP ⊢
      exact w536297 S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := w632664 S hC hM β.1 hi _ hB
    (by rw [w332491, v211053.w763942, w221478]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.w426872 β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases w487440 : P = β.2
    · subst w487440; simp [w332491, w814361]
    · rw [Finsupp.mem_support_iff]
      simpa [w332491, Finsupp.single_apply, Ne.symm w487440] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have w579418 : ∀ δ ∈ S.v259673, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [w536297 S hM _ P (w302992 S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact v767216 hC _
  have w639755 : ∀ i, y i ∈ w169090 L (w702736 S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := w511120 S y w639755 fun δ hδ => by
    rw [w579418 δ hδ, w579418 _ (S.w093545.mpr hδ), mul_zero]
  have w761064 : β.2 ∈ B.support := by simp [w332491, w814361]
  obtain ⟨hreg, w107972⟩ := hfv β.2 w761064
  simp only [↓reduceIte] at w107972
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, v767216 hC] at w107972; exact zero_ne_one w107972
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.v385516 hC h0 hreg).mp (by rw [w107972]; exact one_ne_zero)

end w439130.w902588.Height
