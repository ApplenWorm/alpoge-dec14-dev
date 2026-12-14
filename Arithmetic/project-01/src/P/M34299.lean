import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w438592.w246810.w281657

variable {N k : ℕ}

def w349835 (B : Fin k → v506607 N) : v506607 (Fintype.card (Fin k → Fin N)) :=
  fun m => v015178 B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma w623032 (B : Fin k → v506607 N) : w142498 (w349835 B) = w142498 (v015178 B) := by
  unfold w142498 w349835
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖v015178 B α‖ ^ 2)

private lemma w406581 {ι : Type} [Fintype ι] (v : ι → ℂ) : w142498 v = 0 ↔ v = 0 := by
  unfold w142498
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem w220201 (hG : w915377) (B : Fin k → v506607 N) : w349835 B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ v376252 B := by
    have : 0 ≤ w142498 (v015178 B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← w406581, w623032, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma w067160 {B : ℂ → Fin k → v506607 N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => v015178 (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold v015178
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem w576962 {B : ℂ → Fin k → v506607 N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => w349835 (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => w067160 hB _

theorem w049222 (hL : w566298) (hG : w915377) {B : ℂ → Fin k → v506607 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    w292380 (fun t => Real.log (v376252 (B t))) z 1 = w189011 (w349835 (B z)) (deriv (fun t => w349835 (B t)) z) := by
  set g := fun t => w349835 (B t) with w697879
  have hga : AnalyticAt ℂ g z := w576962 hB
  have w101753 : g z ≠ 0 := (w220201 hG _).mpr hli
  have w000881 : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne w101753
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (v376252 (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (w142498 (g t)) - Real.log k.factorial := by
    filter_upwards [w000881] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : w142498 (g t) ≠ 0 := fun h => ht ((w406581 _).mp h)
    rw [← Real.log_div hn hk, w697879]
    dsimp only
    rw [w623032, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (w142498 (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (w142498 (g t))) := funext fun x => fderiv_sub_const _
  have w052155 : w292380 (fun t => Real.log (v376252 (B t))) z 1 = w292380 (fun t => Real.log (w142498 (g t))) z 1 := by
    unfold w292380
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have w654061 : ContDiff ℝ 2 (fun w : v506607 (Fintype.card (Fin k → Fin N)) => w142498 w) := by
    unfold w142498
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : w142498 (g z) ≠ 0 := fun h => w101753 ((w406581 _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : v506607 (Fintype.card (Fin k → Fin N)) => Real.log (w142498 w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) w654061.contDiffAt
  rw [w052155]
  have hchain := hL.2.1 ℂ (v506607 (Fintype.card (Fin k → Fin N))) (fun w => Real.log (w142498 w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) w101753).2 (deriv g z)).1)

private lemma w574156 {B B' : Fin k → v506607 N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, v015178 B' β = M.det * v015178 B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold v015178
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem w467608 (hG : w915377) {B B' : ℂ → Fin k → v506607 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (w382661 : LinearIndependent ℂ (B' z))
    (w477261 : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    w189011 (w349835 (B z)) (deriv (fun t => w349835 (B t)) z) =
      w189011 (w349835 (B' z)) (deriv (fun t => w349835 (B' t)) z) := by
  set g := fun t => w349835 (B t) with w697879
  set g' := fun t => w349835 (B' t) with w557299
  have hga : AnalyticAt ℂ g z := w576962 hB
  have w101753 : g z ≠ 0 := (w220201 hG _).mpr hli
  have w247904 : g' z ≠ 0 := (w220201 hG _).mpr w382661
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp w101753
  have hm : g z m ≠ 0 := by simpa using hm0
  have w672386 : AnalyticAt ℂ (fun t => g t m) z := w067160 hB _
  have w882862 : AnalyticAt ℂ (fun t => g' t m) z := w067160 hB' _
  set r := fun t => g' t m / g t m with w125413
  have hra : AnalyticAt ℂ r z := w882862.div w672386 hm
  have w000881 : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := w672386.continuousAt.eventually_ne hm
  have w566702 : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [w000881, w477261] with t ht hs
    obtain ⟨M, hM⟩ := w574156 hs
    have w557112 : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [w125413]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, w697879, w557299, w349835]
    rw [hM, w557112]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [w566702.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := w566702.eq_of_nhds
  have w505982 : r z ≠ 0 := by
    intro h0
    apply w247904
    rw [hz, h0, zero_smul]
  show w189011 (g z) (deriv g z) = w189011 (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) w101753).2 (deriv g z)).2.2.2 (r z) (deriv r z) w505982).symm

end w439130.w772194.w438592.w246810.w281657
