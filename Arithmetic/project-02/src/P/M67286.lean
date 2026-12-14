import P.M04669
import P.M08185
import P.M40265

namespace w439130.w902588.v581810

open Module
open scoped Classical NNReal

theorem w008288 : w248245 := by
  intro cl w222759 w590779 rr co w072722 rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨w617143, -, -, -, -, w305471⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.v259673 := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have w962180 : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.w393737 X n i q ≤ 1) → ∀ i, _ := fun j q hq w573381 =>
    w305471 n q (w573381 _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (w183966 cl).1 hq y
  have g2 : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
  have w384715 := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).v957260 := fun i => by
      rw [w121670, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    v379560 cl w222759 w590779 rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [v211053.v957260] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.w393737 X n i q ≤ 1) ∧
      v325187 X n (w481399 M x) x (w571971 j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := w384715 j (by omega)
    obtain ⟨d1, on⟩ := w384715 (j + 1) (by omega)
    simp only [v211053.v957260, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.w380327 n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < w236986 Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.w380327 n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.w380327 n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, w573381, rfl⟩ := on y hy
    have c1 := (w962180 _ q hq w573381 (w571971 j)).v157865 fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((w222759.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => w303875 M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (w183966 cl).2 fun P => ?_, s2⟩
      have w624511 := (w183966 cl).1 (s1 i) P
      rw [Finsupp.add_apply, w950225, w078182 _ ⟨i, P⟩] at w624511 ⊢
      split_ifs at w624511 ⊢ with e
      · have w020316 := (hM.par (M.sp x)).2.1
        rw [e] at w020316 h0 hx
        rw [Finsupp.smul_apply, (w222759.skel L S).2.1, if_neg hx, smul_zero, zero_add, w572447 _ co w020316] at w624511 ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ w571971 j by rw [w571971]; omega)).elim (w624511 l) fun h => h ▸ h0
      · exact w624511)
    refine ⟨(v325187 X n (w481399 M x) x (w571971 j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [w182671 hM, c1] using w573381 i
    · rw [← w399998 X co w617143 n _ (_ • q), map_smul, w399998, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.w393737 X n i q ≤ 1) ∧
      ∀ i, v325187 X n (w481399 M x) x (w571971 i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 w694113 using ih
    obtain ⟨q, hq, w573381, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, v325187 X n (w481399 M x) x (w571971 l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (w673854 X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (w926232 hM (w573381 i) (w452376 hM _ fun l hl =>
        w755185 hM (w962180 _ q hq w573381 _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← w399998 X co w617143, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, w399998, w694113 l (by simpa using hl)], w399998]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (w572447 X co w617143 n _ q).1 ((w183966 cl).1 hq x) _ (by rw [Finsupp.single_eq_same, w571971]; omega)
  choose e e1 e2 w694113 using ex
  refine ⟨e, fun j => ⟨e1 j, w694113 j⟩, e2, fun j => ⟨?_, fun i => (w962180 _ _ (e1 j) (e2 j) _).v633342 ?_⟩⟩
  · rw [← w950225]
    exact ((w590779 L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [w694113]
    split_ifs <;> simp [w623087]

end w439130.w902588.v581810
