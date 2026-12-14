module
public import P.M69918
public import P.M98304
public import P.M33217
public import P.M52190
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743

theorem v568754.w131575 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : v568754 w sc h η P q D R o ε) :
    ∃ s' : v568754 w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      w648824.w974681 sc p s.y lo U δ → w648824.w974681 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem w293010 (hH : w883580.w416668) (hL : w583179 hH) : w098909 := by
  obtain ⟨w809109, w493937⟩ := w993694 hH hL
  obtain ⟨w229224, w544230⟩ := w543148
  obtain ⟨cS, hSc⟩ := w705097
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := w855312 w809109 w229224 cS (max c₁ (4 * w809109 + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm w054873 hf hee he0 hG w328243 w017495 w049095 hρ w076856 hE hε
    w116903 ho hq w100591 hlo w049930 hU hδ w315701 w985160 w275866 hsup w570654 hM S
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le w650868 (le_max_left _ _)).trans hG
  have w054451 : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le w650868 (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le w650868 (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * w809109 + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le w650868 (neg_le_neg (le_max_left _ _))
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) w570654.w350050.1
  have w767044 : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans w570654.w935568
  have w646646 : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ w648824.v670591; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have w438095 : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (w674901 0 e : Λ × Fin (0 + 1) → ℕ) = w674901 0 e' := funext fun α => by simp only [w674901, w438095 α]
    obtain ⟨w084595, w895483⟩ := v568754.w131575 hq' S
    have hD : w330231 h η 0 f e E ≤ w330231 h η 0 f e' (E + 1 / Θ) := by
      unfold w330231
      simp only [w438095]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨w783067, hy2⟩ := v568754.mono (D' := w330231 h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ w650868 (by norm_num))) w646646) (by have := inv_nonneg.mpr w404670.le; linarith)
      w054451 w084595
    refine ⟨w783067, fun w726839 => ?_⟩
    rw [hy2]
    refine w004620 (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (w895483 _ _ _ _ w726839)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have w767579 : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg w423507.le _)
  have hyp : w369613 c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, w054873, hf, hee, he0, hG', w328243, w017495, w049095, hρ, w076856, hE, w767579, w116903, ho, hq, w100591, hlo, w049930, hU, hδ,
      w315701, w985160, w275866, hsup, w570654, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, w147088, hV, hF, hsum⟩ := w134481 (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => w328243 s hs)
  have w853743 : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [w853743 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp w147088 hsum'
  have w966771 := w493937 N.w084270
  have w053091 := w544230 (w835165 := o + sc.T⁻¹ / 4) N.w136271
  obtain ⟨hK1, hK2, w053404, w156710, w438255, w292120, w679507, w755955, w986159, w795476, w387072, w676849⟩ := N.w429411
  have w018201 : w773381 (1 : ℝ≥0) (w323308 m f) = w323308 m f := by
    funext α j k; simp [w773381]
  obtain ⟨w319964, w049452⟩ := v568754.w884142 w018201.symm S
  obtain ⟨w760841, hy0⟩ := v568754.mono (D' := w330231 h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) w319964
  have w498260 : ∑ s ∈ Finset.range (m + 1), w807021 η m f s * (((L.foldl v978183 e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, w853743 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have w080981 : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl v978183 e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, w853743 α hα]
    exact N.w654594 α hα
  obtain ⟨w084595, w895483⟩ := w905999 w966771 w053091 N.w312673 N.w890138 N.hG N.w265309 w147088 hV w080981
    (A := 1) (by rw [NNReal.coe_one]; exact N.w226739) le_rfl N.w285291 (by rw [w498260]; exact N.w916412)
    N.w129118 w116903 N.w910680 (le_max_right _ _) N.w990353 hK1 hK2 w438255 w292120 w679507 w755955 w053404 w156710 le_rfl N.w311306
    w986159 w795476 w387072 w676849 w760841
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * w216018 Θ := ⟨_, rfl⟩
  have w447083 : (A : ℝ) = 1 - 2 * L.sum * (w216018 Θ : ℝ) := by rw [hA]; exact_mod_cast N.w307285
  have w671926 : 0 < (A : ℝ) := by rw [w447083]; linarith [N.w226739]
  have w346887 : A ≠ 0 := by intro h0; rw [h0] at w671926; simp at w671926
  set κ : ℝ≥0 := A⁻¹ with hκ
  have w156534 : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ w346887
  have w332812 : (κ : ℝ) * (1 - 2 * L.sum * w216018 Θ) = 1 := by rw [← w447083]; exact_mod_cast w156534
  obtain ⟨w739943, -, w518615, w900527, w971688, w590779, w228104, fU, w451624⟩ := N.w263792 κ w332812
  have w434411 : w773381 κ (w773381 (1 - 2 * (L.sum : ℝ≥0) * w216018 Θ) (w323308 m f)) = w323308 m f := by
    funext α j k; simp only [w773381]; rw [← mul_assoc, ← hA, w156534, one_mul]
  have w094685 : ∀ α : Λ × Fin (m + 1), w674901 m (L.foldl v978183 e) α = w674901 m e' α := by
    intro α; simp only [w674901, hF]; rw [w853743 α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have w142431 : ∀ α : Λ × Fin (m + 1), Real.log (w674901 m (L.foldl v978183 e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [w094685]; simp [w674901]
  have w690720 : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * w216018 Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.w226739]) κ.coe_nonneg
    linarith
  have w385909 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have w502008 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have w977972 : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← w502008] at w977972
      exact w977972.trans (Real.rpow_le_rpow (by positivity) w570654.w350050.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨w783067, -, w111423⟩ := hSc (k₀ := 0) (k₁ := w355499 η) (lo := lo)
    (U := U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (w480636 := (sc.T ^ 2)⁻¹) κ
    w570654.w350050 w518615 (w332475.mono (by linarith) hsup) N.w052744
    (fun α => by rw [w142431]; exact N.w550998 _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [w142431]; exact N.w555943 _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.w084270.w297860 N.w084270.w687568 N.w084270.rat (N.w129118.trans N.w084270.w751746) N.w084270.w870569
    (by simpa only [w498260] using N.w696228) (fun α => by rw [w142431]; exact N.w166199 _ (Nat.lt_succ_iff.mp α.2.isLt)) N.w977899 w275866
    (by linarith [hyp.w185369]) (fun α => by rw [w434411]; exact N.w289699 α) w739943 w385909 Fintype.card_pos w084595
  obtain ⟨w722579, w722886⟩ := v568754.w884142 w434411 w783067
  obtain ⟨w922847, w015650⟩ := v568754.w131575 (q' := w674901 m e') (funext w094685) w722579
  obtain ⟨w129758, w221368⟩ := v568754.mono (D' := w330231 h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [w498260] using w900527) w971688 w590779 (w228104.trans hc₁) w922847
  refine ⟨w129758, fun w726839 => ?_⟩
  have h0 : w648824.w974681 sc (w858600 h η (w773381 1 (w323308 m f))) w760841.y lo U δ := by
    rw [hy0, w049452, w018201]; exact w726839
  have h1 := w895483 δ h0
  have h2 := w111423 _ h1
  rw [← w722886, w434411] at h2
  have h4 := w015650 _ _ _ _ h2
  rw [← w221368] at h4
  exact w004620 fU (w451624 δ hδ) h4

end w920300.w771498
