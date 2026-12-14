module
public import P.M37104
public import P.M81199
public import P.M59763
public import P.M91942
public import P.M34458
public import P.M88706
public import P.M93379

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w140409

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (S : w529625 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w542988 (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  w701696.w668889 (by rw [S.T_eq]; exact w701696.w487912 S.w509209) (NumberField.house_nonneg _)
    (S.D.w671160 v)

theorem w464230 : w225675 S.D.v932159 ^ 2 ≤ S.w524383 + S.w465045 ^ (-200 : ℤ) := by
  obtain ⟨V₀, w846249, hpr, w592256⟩ := S.w265822 S.D.c₀
  have h1 := S.D.w075954 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (w542988 S S.D.c₀) V₀ w846249 hpr _ w592256
  have h2 := w701696.w972741 S.w509209 (w603083 _) S.w024251
  rw [S.T_eq] at h1
  simp only [w529625.w524383, w529625.Φ]
  linarith

end w140409

namespace w529625

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (S : w529625 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w144202 (hτ : S.E.w696289.τ = S.D.w696289.τ) (w174256 HI : ℝ≥0) (w820497 : (w174256 : ℝ) ≤ S.D.lo)
    (w642599 : (w174256 : ℝ) ≤ g.β * S.w465045 ^ 2) (w316253 : 1 ≤ HI) (w197356 : S.D.hi ≤ HI)
    (w004708 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.w472106 S.D.v932159 w174256 HI S.D.w125775 S.D.w117776 := by
  have hβ := g.w751549
  have hT := S.w509209
  have w404670 : 0 < S.w465045 := by linarith
  have w167635 : ∀ v, S.E.v749107 v = S.D.v749107 v := by
    intro v; simp only [w196957.v749107, hτ, S.w691220]
  have w221785 : ∀ v, S.E.w248530 v = S.D.w248530 v := by
    intro v; simp only [w196957.w248530, S.X_eq, S.w691220, S.w800080]
  have ho : S.D.o ≤ S.w195518 := by
    simp only [w196957.o, w529625.w195518]; rw [S.T_eq]; exact w701696.w301840 hT hβ.le
  have w116903 : 0 ≤ S.D.o := by simp only [w196957.o]; have := sc.T; positivity
  unfold w529625.w472106
  refine ⟨S.D.w361703, w140409.w464230 S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.w946472 HI w316253 w197356 w004708
    rw [S.w800080]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.w255323 v w174256 w820497
    rw [w167635 v, w221785 v, S.w826658]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, w846249, hpr, w592256⟩ := S.w265822 v
    have w943137 : ((S.δ * w174256 : ℝ≥0) : ℝ) = S.w465045 ^ (-40 : ℤ) * w174256 := by
      simp only [w529625.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg w404670.le _)]
    have w284969 : ((S.δ * w174256 : ℝ≥0) : ℝ) ≤ g.β := by
      rw [w943137]; exact w701696.w624726 hT hβ.le w174256.2 w642599
    have w704057 : ((S.δ * w174256 : ℝ≥0) : ℝ) ≤ S.D.w696289.w056814 := by rw [S.w309587]; exact w284969
    have h1 := S.D.w573146 (S.D.ul v) (S.D.off v) (w140409.w542988 S v) v rfl V₀ w846249 hpr _ w592256 (S.δ * w174256) w704057
    rw [w167635 v]
    refine le_trans ?_ h1
    rw [S.w632920 v, S.T_eq]
    have h2 := w701696.w036505 hT (NNReal.coe_nonneg _) w284969 (w603083 _) S.w024251
    simp only [w529625.w524383, w529625.Φ, w529625.w195518]
    linarith
  · have h1 := S.D.w578267 S.B S.hB
    have w775400 : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right w004708 (div_nonneg w116903 hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 w775400
    linarith

set_option maxHeartbeats 800000 in
theorem w997512 (hτ : S.E.w696289.τ = S.D.w696289.τ) (hη : S.w465045⁻¹ ≤ g.η) (w387727 : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (w663229 : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (w836071 : S.E.lo ≤ g.β * S.w465045 ^ 3) :
    w530770 S.E.v932159 S.D.v932159 ≤ w530770 (S.Φ S.D.c₀) (w.w420401 p S.u') + S.w465045 ^ (-31 : ℤ) := by
  have hβ := g.w751549
  have hT := S.w509209
  have w404670 : 0 < S.w465045 := by linarith
  have w458178 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr w404670) hη
  have w971163 : 0 ≤ S.E.lo := le_trans hβ.le S.E.w406919
  have w742603 : 0 < Real.exp (-g.η) := Real.exp_pos _
  have w239113 : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, w103763⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, w742603.le⟩, rfl⟩
  obtain ⟨w170394, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, w971163⟩, rfl⟩
  obtain ⟨w371259, w971392⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have w965683 : 0 < θ := by rw [← NNReal.coe_pos, w103763]; exact w742603
  have w345045 : θ < 1 := by rw [← NNReal.coe_lt_coe, w103763, NNReal.coe_one]; exact w239113
  have w373346 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt w345045
  have w765726 : 0 < w371259 := by rw [← NNReal.coe_pos, w971392]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * w170394 := ⟨_, rfl⟩
  obtain ⟨ε, w998105⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * w371259 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [w998105]; exact mul_pos w373346 w765726
  have hc : ε / (1 - θ) = w371259 := by rw [w998105, mul_div_cancel_left₀ _ w373346.ne']
  have w168476 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [w998105, NNReal.coe_mul, NNReal.coe_sub w345045.le, NNReal.coe_one, w103763, w971392]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, w103763, hloc]
  have w846707 : (0 : ℝ) ≤ t := t.2
  have w545840 : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.w465045 ^ 3 := w545840.trans w836071
  have w828013 : g.β * S.w465045 ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, w995398⟩ : ∃ F, F = S.D.w664428 S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, w590547⟩ : ∃ y, y = w.w420401 p S.u' := ⟨_, rfl⟩
  have hEF : S.E.w664428 S.E.Y = F := by rw [w995398, S.w800080]
  have hOr := S.w024472
  obtain ⟨Or, w230038⟩ : ∃ Or, Or = S.E.w624312 (6 * S.E.w165681 * √sc.T) := ⟨_, rfl⟩
  rw [← w230038] at hOr
  have w532320 : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have w106705 := S.E.w696289.w163821
  have w847779 : 0 < S.E.w696289.w056814 := lt_of_lt_of_le hβ w106705
  have w331296 : 0 < sc.T := by rw [S.T_eq]; positivity
  have w772904 : 0 ≤ Or := by
    rw [w230038]; simp only [w196957.w624312, w196957.w165681]; positivity
  have w585771 := S.w677612
  have hny := w603083 y
  have w897846 : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have w398403 : S.E.w165681 = 4 * sc.T ^ (-9 : ℤ) := rfl
  have w327396 : S.D.w165681 = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨w276529, w669503⟩ : ∃ w276529 : ℝ, w276529 = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.w696289.w056814) +
      S.E.lo * S.w257478 + g.β * (w225675 y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.w696289.w056814 ^ 2) := ⟨_, rfl⟩
  have w800715 := S.E.w698828 hOr w170394 hloc.le
  rw [hEF] at w800715
  have w239453 : θ⁻¹ • (t • F) = w170394 • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ w965683.ne']
  have hg1 : (t : ℝ) * (S.E.w340011 + S.w257478) / θ - w276529 ≤ w628217.v748064 OnePoint.infty (θ⁻¹ • (t • F)) S.E.v932159 := by
    rw [w239453]
    refine le_trans ?_ w800715
    have w592488 : (θ : ℝ) ≠ 0 := by rw [w103763]; exact w742603.ne'
    have e1 : (t : ℝ) * (S.E.w340011 + S.w257478) / θ = w170394 * (S.E.w340011 + S.w257478) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (w225675 y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.w696289.w056814 ^ 2) := by positivity
    rw [w669503, ← w897846]
    nlinarith
  have w752278 := S.E.w156230 hOr S.u' S.w919740 (ε / (1 - θ)) (by rw [hc, w971392]; exact w106705)
  rw [← w590547] at w752278
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * w225675 y ^ 2 - w276529 ≤
      w628217.v748064 OnePoint.infty ((ε / (1 - θ)) • y) S.E.v932159 := by
    refine le_trans ?_ w752278
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, w971392]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.w696289.w056814) := by positivity
    have : 0 ≤ S.E.lo * S.w257478 := mul_nonneg w971163 w585771
    rw [w669503]
    linarith
  have hg3 : w530770 (t • F) y ≤ (t : ℝ) * (S.E.w340011 + S.w257478) := by
    rw [w126598, w044525, w590547, w995398]
    exact mul_le_mul_of_nonneg_left S.w958783 w846707
  have w693009 := S.E.w806323 hOr S.u' S.w919740
  rw [← w590547] at w693009
  have w169087 := w883580.Field.w993584.w464261 _ OnePoint.infty θ ε w965683 w345045 hε0 hg1 hg2 hg3 w693009
  have w815834 : F = w.w420401 p (S.w227202.top w.W) := by
    rw [w459508, w995398]; exact S.w166854.top.symm
  have w592834 : w560912.w880964 (w.w420401 p (S.w227202.top w.W)) (w.w420401 p (S.w227202.v480196 w.W)) := by
    have h := w122012 w.tov166225 p S.w227202 1
    rwa [one_smul, one_smul] at h
  have w339905 : w560912.w880964 (t • F) (t • w.w420401 p (S.w227202.v480196 w.W)) := by
    rw [w815834]; exact w592834.smul t
  have hk : w560912.w746031 (t • F) (t • w.w420401 p (S.w227202.v480196 w.W)) y := by
    rw [w815834, w590547]; exact w560912.w880964.w305559 w592834 S.w729782 t
  have hζ := S.E.w008731 S.u' S.w919740
  rw [← w590547] at hζ
  have w761064 := S.D.w946472 t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact w663229)
    (by rw [htc]; exact hθ) (htT.trans w828013)
  rw [← w995398] at w761064
  obtain ⟨V₀, w846249, hpr, w592256⟩ := S.w265822 S.D.c₀
  have w423081 := S.D.w413964 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (w140409.w542988 S S.D.c₀) S.D.c₀ rfl V₀ w846249 hpr _ w592256
  have hβ' : -((t : ℝ) * (S.D.w117776 + S.w257478)) ≤ w530770 (S.Φ S.D.c₀) (t • w.w420401 p (S.w227202.v480196 w.W)) := by
    rw [w659468]
    have h := mul_le_mul_of_nonneg_left S.negY w846707
    unfold w529625.Φ
    linarith
  rw [sub_sub] at w169087
  have w221939 := w883580.Field.w993584.swap _ OnePoint.infty (S.D.v749107 S.D.c₀) ε w339905 hk w169087 hζ S.D.w361703 w761064 w423081 hβ'
  have hω : w225675 S.D.v932159 ^ 2 ≤ S.w465045 ^ 6 + 1 := by
    have h1 := w140409.w464230 S
    have h2 : S.w465045 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.w524383 ≤ S.w465045 ^ 6 := S.w024251
    linarith
  have w921392 : g.β / (2 * S.w465045) ≤ ε := by rw [w168476]; exact w022318 w404670 hη w387727 hβ.le
  have w343387 : (ε : ℝ) ≤ g.β := by rw [w168476]; nlinarith
  have hnum := w553490.w436101 (T := sc.T) (w056814 := S.E.w696289.w056814) (k := S.E.cur.k) (lo := S.E.lo) (w257478 := S.w257478)
    (ny := w225675 y) (w824006 := w225675 F) (w162549 := w225675 S.D.v932159) (Or := Or) hT S.T_eq hβ w106705 w532320
    (by rw [w230038]; rfl) w921392 w343387 w846707 htT w971163 w836071 w585771 S.w884194 hny (by rw [w590547]; exact S.w691713)
    (w603083 _) (by rw [w995398]; exact S.w655958) (w603083 _) hω
  rw [w889675] at w221939
  rw [← w669503] at hnum
  rw [w327396, w398403] at w221939
  have w585332 : (ε : ℝ) * w530770 S.E.v932159 S.D.v932159 ≤ ε * w530770 (w.w420401 p (S.xs S.D.c₀)) y + t * (S.D.w117776 + S.w257478) -
      (t * S.D.w117776 - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * w225675 F + ε * w225675 y) +
      w225675 S.D.v932159 * √((ε : ℝ) ^ 2 * ((w225675 y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (w276529 + t * w225675 F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.w696289.w056814))) := w221939
  have hfin : (ε : ℝ) * w530770 S.E.v932159 S.D.v932159 ≤ ε * (w530770 (S.Φ S.D.c₀) y + S.w465045 ^ (-31 : ℤ)) := by
    clear * - w585332 hnum
    unfold w529625.Φ
    linarith
  rw [← w590547]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end w529625

end w883580.Field.v690086.w993584
