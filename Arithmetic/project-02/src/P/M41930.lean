import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w839562.v224196 {L : Type} [Field L] {S : w753444 L} (E : ∀ i, v211053 L (S.K i)) (δ γ : S.w931005) (h : γ.1 = δ.1)
    (w713276 : γ ≠ δ) (h0 : (E δ.1).v957260 = 0) (hp : ∀ ε : S.w931005, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, v211053.v957260, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => w713276 (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem w320633 : w109150 := by
  intro w265480 K w779923 cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := w265480.w482450
  have hβ : β ∈ S.v259673 := (Finset.mem_filter.1 he).1
  obtain ⟨-, w144888, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, w816711⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.w931005, M.w393737 X n γ.1 q = 1 → (∀ x, M.Over x γ → x.v494659 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.w224517 γ).1 (q * M.gen X γ ^ n) = M.w393737 X n (S.w224517 γ).1 q ∧
      γ.2.v121985 (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.v121985 (M.w785338 X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.v121985 (M.w785338 X n q γ.1 * S.gen γ ^ n) = (v964276 L (M.w785338 X n q γ.1) + n • ((S.X γ.1).K + S.w426872 γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, w991243⟩ := w779923 L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, w289150.w393737] at h
    have w575353 : M.w785338 X n q γ.1 ≠ 0 := (hM.tow398337.w978195 h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.w428718 q0).1 ((w183966 cl).1 hq x)
    · rw [w991243 h.le, cl.w633397 _ _ _ _ _ (mul_ne_zero w575353 (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.w633397 _ _ _ _ _ w575353 (zpow_ne_zero n (sg γ).1), γ.2.w674486 cl.w633397 (sg γ).1, (sg γ).2,
        Finsupp.add_apply, v432712 cl.w907986 w575353]
      rfl
  have w347583 : ∀ q ∈ X.R n 0, ∀ γ ∉ S.v259673, M.w393737 X n γ.1 q = 1 →
      0 ≤ (v964276 L (M.w785338 X n q γ.1) + n • ((S.X γ.1).K + S.w426872 γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨w456038, w475049, -, w824431, w353047⟩ := key q hq γ h
    rw [← w353047, ← w824431, ← γ.2.w428718 ((hM.tow398337.w978195 w475049.le).1 w475049)]
    exact (hM.value γ _ ⟨w456038, w475049.le, by rw [S.w104225.1 hγ]; exact w475049.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.v259673, M.w393737 X n γ.1 q = 1 →
      w553964 (M.w393737 X n (S.w224517 γ).1 q) ≤ γ.2.v121985 (M.w785338 X n q γ.1 * S.gen γ ^ n) * M.v725453 γ := fun q hq γ hγ h => by
    obtain ⟨w456038, w475049, w303567, w824431, -⟩ := key q hq γ h
    rw [← w303567, ← w824431]
    exact (K.w034263 L Ω F t ht X b S M hM.pre γ hγ _ w456038 w475049).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, w289150.w393737] at h
  have w555943 := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.w393737 X n i q ≠ 0 := fun i => (map_ne_zero _).2 (w555943 i)
  have main : w553964 (M.w393737 X n (S.w278090 β).1 q) ≤ β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) * M.v113546 β := by
    obtain ⟨c, c0, hc⟩ := hM.w294382 (S.w224517 β).1 (w555943 _)
    replace hc : M.w393737 X n (S.w224517 β).1 (c • q) = 1 := by rwa [w289150.w393737, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.w093545.2 f1
    have g2 := (w816711 _ g1).2 (Or.inr rfl)
    have hc' : M.w393737 X n (S.w224517 (S.w278090 β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨w456038, w475049, -, w824431, -⟩ := key q hq β h
    obtain ⟨-, w079641, -, w285968, w924829⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.w224517 β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.w140320 L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ w079641)
    have s2 := M.w943250 cl (fun z => by simp [z] at w475049) w456038
    rw [w289150.w361913, s1, if_pos hβ, one_smul, ← e, w824431, w285968, w924829] at s2
    have w624511 := w839562.v224196 (fun i => v964276 L (M.w785338 X n (c • q) i) + n • ((S.X i).K + S.w426872 i)) _ _ g2
      (fun z => f2 (S.w818513 z)) (by
        rw [v211053.w763942, cl.w962636 _ _ (M.w785338 X n _ _) ((hM.tow398337.w978195 hc.le).1 hc),
          v211053.w276862, ← w753444.d,
          (hB.2 _ (S.w093545.2 hβ)).2 (by rw [S.w460929]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 w694113 => by
        simpa only [] using w347583 _ hq' ε (fun z => ((w816711 ε z).1 e1).elim e2 w694113) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have w915672 := congrArg w553964 hc
    rw [S.w460929, (ln _ f1).2] at c2
    rw [w182671 hM, w309752 (by simpa using c0) (v0 _)] at c2 w915672
    rw [w289150.v113546]
    linarith [w094607]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := w347583 q hq _ hP h
    rw [Finsupp.add_apply, v432712 (f := M.w785338 X n q _) cl.w907986 ((hM.tow398337.w978195 h.le).1 h)] at this
    simpa [w144888, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.w393737 X n i q) (Finset.mem_univ (S.w278090 β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (w240364 ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end w439130.w902588.w880667
