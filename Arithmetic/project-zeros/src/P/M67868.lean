module

public import P.M05019
public import P.M69444
public import P.M87392
public import P.M71475
public import P.M99868
public import P.M07996
public import P.M35787
public import P.M48199
import P.M26407
import P.M07851
import P.M28661
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w654942

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.Filter.w114285

theorem w617632 {sc : w816080} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * w648824.v670591 sc 3 ≤ w648824.v670591 sc 4 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : w648824.v670591 sc 3 = w648824.v670591 sc 4 ^ 3 := by
    unfold w648824.v670591
    rw [← Real.rpow_mul_natCast w404670.le]
    norm_num
  have h4 : w648824.v670591 sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold w648824.v670591
    rw [e, Real.rpow_neg w404670.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ w648824.v670591 sc 4 := w354834 sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem w266981 (s : w816080) (ht : w648824.w841544 s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have w234203 : 0 < s.T := by linarith [s.w487912]
  have w795413 : 1 ≤ s.T := by linarith [s.w487912]
  have w739633 : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg w234203.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := w739633 ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 w234203.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have w114572 : 0 ≤ s.T⁻¹ := inv_nonneg.2 w234203.le
  have w018517 : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w795413
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.w840497
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.w126749.le w234203.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one w114572 w018517 (by norm_num)

theorem w017818 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : w816080, w579524 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], w518834 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : w131897 → w231710 (κ := κ) Q', w369767 B →
      sc.ω.w953472 (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : w131897 → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        w098394 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.w420401 P ((w453656 (κ := κ) ϖ R' K).Y B))
          ((w.core P).v133105 (ϖ⁻¹ • w357961.w080701.v036057 (w.core P).W' (5 * ϖ * m)
            (w211686 (w.sys P h7) (5 * ϖ) (w019855 g i₀ kl w202795) Z))) ≤ w648824.v670591 sc 4 := by
  obtain ⟨w151962, ch, w800729⟩ := w920300.Filter.w072878
  obtain ⟨w230289, cr, hrc⟩ := w033258 hH
  obtain ⟨cs, w221939⟩ := w703473
  refine ⟨w230289, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS R' hR1 w043364 sc' w745764 hω hT hG hn Q' _ w764736 w463900 K B hB
  subst hn
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w312751 : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ w650868 h).trans hS.w241964
  have w813904 : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.w654594.2.2.2.1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := hE.w430472
  have w394628 : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.w340158).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.w340158.trans hS.r_le_n
  have w458178 := g.w890138
  have w055743 := g.w751549
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have w865228 : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ w202795).trans hS.w242219) w458178.le
    exact (Real.exp_le_exp.mpr hK).trans hE.w654594.2.2.1
  have w070453 : sc.T ≤ ϖ := by
    rw [hS.w631386]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ w857782 (by omega)).trans w813904
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right w055743.le w603626
    nlinarith
  have w263270 : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.w631386]
    have := mul_le_mul_of_nonneg_left w865228 w055743.le
    nlinarith
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w201285 : ϖ ≠ 0 := fun h => by rw [h] at w845218; simp at w845218
  have w831995 := w800729 w sc' g (w745764.mono (by omega)) Θ w285456 (by rw [hT]; exact w312751 ch (by omega)) κ sc'.n
    hS.w562341 w394628 hS.w823281 ϖ R' (by rw [hT]; exact w070453) (by rw [hT]; exact w263270) (by rw [hG]; exact hR1)
    (by rw [hG]; exact w043364) Q' (by rw [hT]; exact w764736.mono (pow_le_pow_right₀ w320978 (by omega)))
    (by rw [hT]; exact w463900) _ K B hB
  have w138051 := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl w202795 (hS.mono le_rfl (by omega))
    R' hR1 w043364 sc' (w745764.mono (by omega)) hω hT hG rfl Q' (w764736.mono (pow_le_pow_right₀ w320978 (by omega))) w463900 K B hB
  rw [hω] at w831995
  have w032394 : w648824.v670591 sc' 3 = w648824.v670591 sc 3 := by unfold w648824.v670591; rw [hT]
  have w376869 := w617632 (le_trans (pow_le_pow_left₀ (by norm_num) w285456 100) (w312751 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := w266981 sc hE.w350050
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact w266981 sc' w745764.w350050
  have hmeas : MeasurableSet (w019855 g i₀ kl w202795) := by unfold w019855; exact measurableSet_Ioc
  have w285096 : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ w857782))
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w831995 w138051) (by norm_num) ?_
  rintro P hP ⟨hPs, w895930⟩ h7 Z w512847
  obtain ⟨-, w768970⟩ := sc.w694196 P hP
  have w515559 : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.w694196
    rw [hω] at hw
    exact (hw P hP).2
  have w332728 : ∀ α : w536022 κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : w536022 κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) w515559 _
    linarith
  obtain ⟨E, w904687, w748464⟩ := w177933 (q := fun α : w536022 κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [w332728 α, sc'.w282656]
      exact_mod_cast h2)
  have w515585 : w098394 sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨w904687, fun α => (w748464 α).trans ?_⟩
    rw [div_le_iff₀ (w332728 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.w282656.le (w332728 α).le
    linarith
  have w504623 : w369767 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    w063112.w523873 w515585.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have w336062 : w369767 Z :=
    w063112.w523873 w512847.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have w418460 : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have w308160 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have w108215 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) w768970
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have w143865 : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' w308160
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left w108215 w143865
      _ ≤ _ := hE.w350050.2.1
  set w062847 := w211686 (w.sys P h7) (5 * ϖ) (w019855 g i₀ kl w202795)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set w742726 := w211686 (w.sys P h7) (5 * ϖ) (w019855 g i₀ kl w202795) Z with hXZ
  have w430034 : w742726 = w211686 (w.sys P h7) (5 * ϖ) (w019855 g i₀ kl w202795)
      (fun ω k i => v040221 (P : ℕ) sc'.n (Z ω k i)) :=
    w010602 (w.sys P h7) hmn (5 * ϖ) hmeas w336062
  have w088749 : w098394 sc.τ (fun α ω => v040221 (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    w861081 hmn w512847
  have w585332 := w221939 w sc Θ w285456 (w312751 cs (by omega)) hE.w350050 κ sc'.n hS.w562341 w394628 hS.w823281 P h7 w418460 ϖ
    (by exact_mod_cast w845218) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ w088749 w515585
  have w562297 : v050344 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) w062847 :=
    w681309 (w.sys P h7) (5 * ϖ) hmeas w504623 le_rfl
  have w045898 : v050344 Z w742726 := w681309 (w.sys P h7) (5 * ϖ) hmeas w336062 hmn
  have w338756 : w406324 (ϖ⁻¹ • w062847) := ((w140289 _).1.smul _ _ w562297).w982659 w504623.1
  have w840328 : w406324 (ϖ⁻¹ • w742726) := ((w140289 _).1.smul _ _ w045898).w982659 w336062.1
  have w269974 : ϖ⁻¹ • v036057 (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) w742726 =
      v036057 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • w742726) := by
    rw [← w861007 w336062 w045898]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ w201285, one_mul]
  have w759487 := w894238 (w.sys P h7) ϖ hmeas w504623
  have w110546 : dist (w.A.w420401 P ((w966174 ϖ R' fun v => w117314 (κ := κ) K v).Y B)) ((w.core P).v133105 (ϖ⁻¹ • w062847)) ≤
      w648824.v670591 sc 3 := by
    rw [← w032394, hXE, ← w759487]
    exact hPs h7 E w515585
  have hc1 := w895930 (ϖ⁻¹ • w062847) w338756
  have w009678 : dist ((w.core P).v133105 (v036057 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • w062847)))
      ((w.core P).v133105 (v036057 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • w742726))) ≤ dist (ϖ⁻¹ • w062847) (ϖ⁻¹ • w742726) := by
    rw [(w.core P).w188693.dist_eq]
    exact w538842 w338756 w840328 _
  have hc3 : dist (ϖ⁻¹ • w062847) (ϖ⁻¹ • w742726) ≤ w648824.v670591 sc 4 / 2 := by
    rw [dist_comm, w430034]
    exact w585332
  rw [w269974]
  have w631905 := dist_triangle (w.A.w420401 P ((w453656 (κ := κ) ϖ R' K).Y B))
    ((w.core P).v133105 (v036057 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • w062847)))
    ((w.core P).v133105 (v036057 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • w742726)))
  have h0 := w354834 sc 3
  linarith

end w920300.Filter.w654942
