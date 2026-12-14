import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

namespace w517339

theorem w321085 (T : v483322) {L : Type} [Field L] (S : w753444 L) (n : ℤ) (β : S.w931005) :
    S.gen β ^ n ≠ 0 ∧ β.2.v121985 (S.gen β ^ n) = (n • (S.X β.1).K + n • S.w426872 β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.w674486 T.w537204.w482450.w633397 (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem w261796 (T : v483322) {L : Type} [Field L] (S : w753444 L) (n : ℤ) (i : S.ι)
    (Z : Finset (w877358 L (S.K i))) (c : w877358 L (S.K i) → L)
    (h : 2 * (w236986 L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.w426872 i + (0 : ∀ j, v211053 L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have w795580 : (n • (S.X i).K + n • S.w426872 i).v957260 = n * S.d i := by
    rw [v211053.w763942, v211053.w276862, v211053.w276862, w753444.d, v211053.w763942]
    ring
  obtain ⟨q, hq, w573381⟩ := T.w537204.form.eval L (S.K i) (n • (S.X i).K + n • S.w426872 i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => w321085 T S n ⟨i, P⟩) (by rw [w795580]; exact h)
  refine ⟨q, ?_, w573381⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem w612760 {L : Type} [Field L] (S : w753444 L) (i : S.ι) :
    (S.v259673.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold w753444.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end w517339

open w517339 in
theorem w582643 : w517339 := by
  intro T L _ S E n l hB hE w965006 hn
  obtain ⟨hd, -, -, w375780, w234761, hmem, -⟩ := T.loc.skel L S
  have w052936 : ∀ β ∈ E, β ∈ S.v259673 ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [w753444.w076362, Finset.mem_filter] at this
    exact this
  have w751357 : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.w426872 i + (0 : ∀ j, v211053 L (S.K j)) i),
      ∀ P ∈ (E.image S.w224517).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.w224517 ⟨i, P⟩) := by
    intro i hi
    apply w261796 T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.w224517).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, w152810, hβ⟩ := hP
      obtain ⟨β', w425082, hβ'⟩ := hP'
      have w526626 := (w052936 β w152810).1
      have w375462 := (w052936 β' w425082).1
      obtain ⟨w291978, -⟩ := (w234761 hB β w526626).2 (hE w152810)
      obtain ⟨-, -, -, hiff⟩ := w375780 β w526626 w291978
      have hc := (hiff (S.w224517 β') (S.w093545.mpr w375462)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact w965006 β w152810 (S.w818513 h ▸ w425082)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb w869903 using w751357
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.w426872 i + (0 : ∀ j, v211053 L (S.K j)) i),
      ∀ P ∈ S.v259673.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.w224517 ⟨i, P⟩).2.val (y₁ (S.w224517 ⟨i, P⟩).1 * S.gen (S.w224517 ⟨i, P⟩) ^ n) := by
    intro i hi
    apply w261796 T S n i
    rw [w612760]
    have := hd i
    nlinarith
  choose w660904 w336925 w134002 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else w660904 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = w660904 i h := fun i h => by simp [y, h.ne']
  have w983021 : ∀ β ∈ S.v259673, 0 < S.d β.1 → S.d (S.w224517 β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.w224517 β) (S.w093545.mpr hβ)).mpr (by rw [S.w460929]; exact h)
    exact this
  have w114894 : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact w336925 i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.w093545.mpr hβ
      generalize hγ : S.w224517 ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.w224517 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.w460929]
      have w573381 := w134002 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at w573381
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, w573381, w114894]
    ·
      have w573381 := w134002 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (w983021 _ hβ h)]
      exact w573381
  · obtain ⟨w526626, w675720⟩ := w052936 β hβ
    obtain ⟨i, P⟩ := β
    have hj := w983021 _ w526626 w675720
    have w573381 := w134002 i w675720 P (Finset.mem_preimage.mpr w526626)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i w675720, w573381]
    generalize hγ : S.w224517 ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.w224517 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.w460929]
    have hb := w869903 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, w114894]

end w439130.w893729.Loc
