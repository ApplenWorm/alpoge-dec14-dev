module
public import P.M73945
public import P.M64465
public import P.M41719
public import P.M69214
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace w387988

open PowerSeries Filter Topology

private theorem w262914 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (w186983 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [w186983, coeff_mk]

private theorem w382761 (f : ℂ → ℂ) :
    constantCoeff (w186983 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, w262914]
  simp

private theorem w017032 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s + g s) = w186983 f + w186983 g := by
  ext n
  rw [map_add, w262914, w262914, w262914,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem w145541 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s * g s) = w186983 f * w186983 g := by
  ext n
  rw [w262914, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [w262914, w262914]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem w751851 (c : ℂ) : w186983 (fun _ ↦ c) = C c := by
  ext n
  rw [w262914, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem w197844 : w186983 (fun s ↦ s) = X := by
  ext n
  rw [w262914, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem w631902 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    w186983 (fun s ↦ f s ^ n) = w186983 f ^ n := by
  induction n with
  | zero => simpa using w751851 1
  | succ n ih =>
    simp only [pow_succ]
    rw [w145541 (by fun_prop) hf, ih]

private theorem w799341 {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    w186983 f = 0 := by
  ext n
  rw [w262914, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem w047273 (q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ q.eval t) 0 ∧ w186983 (fun t ↦ q.eval t) = (q : ℂ⟦X⟧) := by
  induction q using Polynomial.induction_on with
  | C a => simpa using ⟨analyticAt_const, w751851 a⟩
  | add q r hq hr =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    exact ⟨hq.1.add hr.1, by rw [w017032 hq.1 hr.1, hq.2, hr.2]⟩
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    refine ⟨by fun_prop, ?_⟩
    have hp := w631902 (f := fun s : ℂ ↦ s) analyticAt_id (n + 1)
    rw [w145541 analyticAt_const (by fun_prop), w751851, hp,
      w197844]

private theorem w120068 (Q : Polynomial (Polynomial ℂ)) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun t ↦ Q.evalEval t (g t)) 0 ∧
      w186983 (fun t ↦ Q.evalEval t (g t)) = Polynomial.aeval (w186983 g) Q := by
  induction Q using Polynomial.induction_on with
  | C q =>
    simp only [Polynomial.evalEval_C, Polynomial.aeval_C]
    exact (w047273 q).imp id fun h ↦ h.trans (by simp [algebraMap_apply'])
  | add Q R hQ hR =>
    simp only [Polynomial.evalEval_add, map_add]
    exact ⟨hQ.1.add hR.1, by rw [w017032 hQ.1 hR.1, hQ.2, hR.2]⟩
  | monomial n q _ =>
    obtain ⟨hq, hq'⟩ := w047273 q
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine ⟨hq.mul (hg.pow _), ?_⟩
    rw [w145541 (f := fun t ↦ q.eval t) (g := fun t ↦ g t ^ (n + 1)) hq (hg.pow _),
      hq', w631902 hg]
    simp [algebraMap_apply']

private theorem w248803 (Q : Polynomial (Polynomial ℂ)) (u : ℂ⟦X⟧) :
    constantCoeff (Polynomial.aeval u Q) = Q.evalEval 0 (constantCoeff u) := by
  induction Q using Polynomial.induction_on with
  | C q => simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero, Polynomial.evalEval_C]
  | add Q R hQ hR => simp [hQ, hR]
  | monomial n q _ =>
    simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero, Polynomial.evalEval_C,
      Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X]

private theorem w896951 (Q : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    Q.evalEval x y = (Q.map (Polynomial.evalRingHom x)).eval y := by
  induction Q using Polynomial.induction_on with
  | C q => simp [Polynomial.evalEval_C]
  | add Q R hQ hR => simp [Polynomial.evalEval_add, hQ, hR]
  | monomial n q _ =>
    simp [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X]

private theorem w337457 (q : Polynomial ℂ) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ q.eval w.1) v := by
  induction q using Polynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add q r hq hr => simpa only [Polynomial.eval_add] using hq.fun_add hr
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact analyticAt_const.fun_mul (analyticAt_fst.fun_pow _)

private theorem w565855 (Q : Polynomial (Polynomial ℂ)) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ Q.evalEval w.1 w.2) v := by
  induction Q using Polynomial.induction_on with
  | C q =>
    simp only [Polynomial.evalEval_C]
    exact w337457 q v
  | add Q R hQ hR => simpa only [Polynomial.evalEval_add] using hQ.fun_add hR
  | monomial n q hq =>
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X] at hq ⊢
    exact (w337457 q v).fun_mul (analyticAt_snd.fun_pow _)

private theorem w818530 (Q : Polynomial (Polynomial ℂ)) (u : ℂ⟦X⟧)
    (hu : Polynomial.aeval u Q = 0)
    (hd : (Polynomial.derivative Q).evalEval 0 (constantCoeff u) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ w186983 g = u := by
  set u₀ := constantCoeff u with w407711
  set F : ℂ × ℂ → ℂ := fun w ↦ Q.evalEval w.1 w.2 with hF
  have hFa : AnalyticAt ℂ F (0, u₀) := w565855 Q _
  have cdf : ContDiffAt ℂ 1 F (0, u₀) := hFa.contDiffAt
  set d := (Polynomial.derivative Q).evalEval 0 u₀ with hd'
  have w706694 : HasFDerivAt (fun y : ℂ ↦ F (0, y))
      ((fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) u₀ :=
    (hFa.differentiableAt.hasFDerivAt).comp u₀ (hasFDerivAt_prodMk_right (0 : ℂ) u₀)
  have hderiv : HasDerivAt (fun y : ℂ ↦ F (0, y)) d u₀ := by
    have h := (Q.map (Polynomial.evalRingHom 0)).hasDerivAt u₀
    rw [Polynomial.derivative_map] at h
    simpa only [hF, hd', w896951] using h
  have heq : (fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d :=
    w706694.unique hderiv.hasFDerivAt
  have hinv : ((fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := by
    rw [heq]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd), ?_⟩
    ext
    simp
  set g := cdf.implicitFunction one_ne_zero hinv with hg
  have hg0 : g 0 = u₀ := cdf.implicitFunction_apply_self one_ne_zero hinv
  have w783857 : ContDiffAt ℂ 1 g 0 := cdf.contDiffAt_implicitFunction one_ne_zero hinv
  have hga : AnalyticAt ℂ g 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((w783857.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero)
  have hF0 : F (0, u₀) = 0 := by
    simp only [hF]
    rw [← w248803, hu, map_zero]
  have w000881 : ∀ᶠ t in 𝓝 (0 : ℂ), F (t, g t) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero hinv] with t ht
    rw [ht, hF0]
  obtain ⟨_, hT⟩ := w120068 Q hga
  have w432456 : Polynomial.aeval (w186983 g) Q = 0 := by
    rw [← hT]
    exact w799341 w000881
  refine ⟨g, hga, ?_⟩
  have hcomp : (constantCoeff : ℂ⟦X⟧ →+* ℂ).comp (algebraMap (Polynomial ℂ) ℂ⟦X⟧) =
      Polynomial.evalRingHom 0 := by
    refine RingHom.ext fun q ↦ ?_
    simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero]
  refine w915160 (Q.map (algebraMap (Polynomial ℂ) ℂ⟦X⟧)) u₀ ?_
    (by rw [w382761, hg0]) rfl ?_ ?_
  · rw [Polynomial.map_map, hcomp, Polynomial.derivative_map, ← w896951]
    exact (Units.mk0 d hd).isUnit
  · rwa [Polynomial.eval_map_algebraMap]
  · rwa [Polynomial.eval_map_algebraMap]

private theorem w864646 (q : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) ℂ⟦X⟧ q = (q : ℂ⟦X⟧) := by
  simp [algebraMap_apply']

private theorem v063837 (P : Polynomial (Polynomial ℂ)) (a : Polynomial ℂ) :
    ((P.eval a : Polynomial ℂ) : ℂ⟦X⟧) = Polynomial.aeval (a : ℂ⟦X⟧) P := by
  induction P using Polynomial.induction_on with
  | C q => simp [w864646]
  | add P R hP hR => simp [hP, hR]
  | monomial n q _ => simp [w864646]

private theorem w345052 {q : Polynomial ℂ} {n : ℕ} (h : X ^ n ∣ (q : ℂ⟦X⟧)) :
    Polynomial.X ^ n ∣ q := by
  rw [Polynomial.X_pow_dvd_iff]
  rw [PowerSeries.X_pow_dvd_iff] at h
  intro d hd
  simpa [Polynomial.coeff_coe] using h d hd

private theorem w714797 (P : Polynomial (Polynomial ℂ)) (φ ψ : ℂ⟦X⟧) :
    φ - ψ ∣ Polynomial.aeval φ P - Polynomial.aeval ψ P := by
  simpa [Polynomial.eval_map_algebraMap] using
    Polynomial.sub_dvd_eval_sub φ ψ (P.map (algebraMap (Polynomial ℂ) ℂ⟦X⟧))

private theorem w323262 (P : Polynomial (Polynomial ℂ)) (ξ : ℂ⟦X⟧)
    (hP : Polynomial.aeval ξ P = 0) (hd : Polynomial.aeval ξ (Polynomial.derivative P) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ w186983 f = ξ := by
  classical
  have hex : ∃ e, coeff e (Polynomial.aeval ξ (Polynomial.derivative P)) ≠ 0 := by
    by_contra h
    exact hd (PowerSeries.ext fun n ↦ by simpa using not_not.mp (not_exists.mp h n))
  set e := Nat.find hex with he
  have w493049 : coeff e (Polynomial.aeval ξ (Polynomial.derivative P)) ≠ 0 := Nat.find_spec hex
  have w802605 : ∀ d < e, coeff d (Polynomial.aeval ξ (Polynomial.derivative P)) = 0 :=
    fun d hd ↦ not_not.mp (Nat.find_min hex hd)
  set a : Polynomial ℂ := trunc (2 * e + 2) ξ with ha
  obtain ⟨w, hw⟩ := w045577 ξ (2 * e + 2)
  set u : ℂ⟦X⟧ := X ^ (e + 1) * w with hu
  have hξ : ξ = (a : ℂ⟦X⟧) + X ^ (e + 1) * u := by
    rw [hu, ← mul_assoc, ← pow_add, show e + 1 + (e + 1) = 2 * e + 2 by ring, ← hw]
    ring
  have hPa : Polynomial.X ^ (2 * e + 2) ∣ P.eval a := by
    refine w345052 ?_
    rw [v063837]
    have h1 := w714797 P ξ a
    rw [hP, zero_sub] at h1
    exact (dvd_neg.mp ((Dvd.intro w hw.symm).trans h1))
  have hdiff : X ^ (2 * e + 2) ∣ Polynomial.aeval ξ (Polynomial.derivative P) -
      ((Polynomial.eval a (Polynomial.derivative P) : Polynomial ℂ) : ℂ⟦X⟧) := by
    rw [v063837]
    exact (Dvd.intro w hw.symm).trans (w714797 _ ξ a)
  rw [PowerSeries.X_pow_dvd_iff] at hdiff
  have hcoe : ∀ d < 2 * e + 2, (Polynomial.eval a (Polynomial.derivative P)).coeff d =
      coeff d (Polynomial.aeval ξ (Polynomial.derivative P)) := by
    intro d hd
    have := hdiff d hd
    rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at this
    exact this.symm
  have w972836 : Polynomial.X ^ e ∣ Polynomial.eval a (Polynomial.derivative P) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [hcoe d (by omega)]
    exact w802605 d hd
  obtain ⟨c₀, hc₀⟩ := hPa
  obtain ⟨c₁, hc₁⟩ := w972836
  have w323533 : c₁.coeff 0 ≠ 0 := by
    have h := hcoe e (by omega)
    simp only [hc₁, Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h
    rw [h]
    exact w493049
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (P.map (Polynomial.C : Polynomial ℂ →+*
    Polynomial (Polynomial ℂ))) (Polynomial.C a)
    (Polynomial.C (Polynomial.X ^ (e + 1)) * Polynomial.X)
  set Q : Polynomial (Polynomial ℂ) := Polynomial.C (Polynomial.X * c₀) +
    Polynomial.C c₁ * Polynomial.X + Polynomial.C Polynomial.X * k * Polynomial.X ^ 2 with hQ
  have w759487 : Polynomial.C (Polynomial.X ^ (2 * e + 1)) * Q =
      P.comp (Polynomial.C a + Polynomial.C (Polynomial.X ^ (e + 1)) * Polynomial.X) := by
    rw [Polynomial.comp, ← Polynomial.eval_map, hk, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, hc₀, hc₁, hQ]
    simp only [map_mul, map_pow]
    ring
  have w659561 : Polynomial.aeval u Q = 0 := by
    have h := congrArg (Polynomial.aeval u) w759487
    rw [map_mul, Polynomial.aeval_comp] at h
    have w660186 : Polynomial.aeval u (Polynomial.C a + Polynomial.C (Polynomial.X ^ (e + 1)) *
        Polynomial.X) = ξ := by
      simp [w864646, hξ]
    rw [w660186, hP, Polynomial.aeval_C, w864646] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    simp [X_ne_zero]
  have hu0 : constantCoeff u = 0 := by simp [hu]
  have w585416 : (Polynomial.derivative Q).evalEval 0 (constantCoeff u) ≠ 0 := by
    rw [hu0, hQ]
    simpa [Polynomial.evalEval_C, Polynomial.evalEval_X, Polynomial.evalEval_mul,
      Polynomial.evalEval_add, Polynomial.coeff_zero_eq_eval_zero] using w323533
  obtain ⟨g, hg, hgu⟩ := w818530 Q u w659561 w585416
  refine ⟨fun t ↦ a.eval t + t ^ (e + 1) * g t, ?_, ?_⟩
  · exact (w047273 a).1.add ((analyticAt_id.pow _).mul hg)
  · have hp := w631902 (f := fun s : ℂ ↦ s) analyticAt_id (e + 1)
    rw [w017032 (f := fun t ↦ a.eval t) (g := fun t ↦ t ^ (e + 1) * g t)
      (w047273 a).1 ((analyticAt_id.pow _).mul hg),
      w145541 (f := fun t ↦ t ^ (e + 1)) (analyticAt_id.pow _) hg, hp,
      w197844, (w047273 a).2, hgu, hξ]

private theorem w869805 (P : Polynomial (Polynomial ℂ)) (hP0 : P ≠ 0)
    (ξ : ℂ⟦X⟧) (hP : Polynomial.aeval ξ P = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ w186983 f = ξ := by
  classical
  have hex : ∃ n, ∃ Q : Polynomial (Polynomial ℂ), Q ≠ 0 ∧ Q.natDegree = n ∧
      Polynomial.aeval ξ Q = 0 := ⟨_, P, hP0, rfl, hP⟩
  obtain ⟨Q, w307765, w308868, hQ⟩ := Nat.find_spec hex
  refine w323262 Q ξ hQ fun hD ↦ ?_
  have w795580 : Q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hQ w307765
    rw [Polynomial.aeval_C, w864646, Polynomial.coe_eq_zero_iff] at hQ
    exact w307765 (by rw [hQ, map_zero])
  have hD0 : Polynomial.derivative Q ≠ 0 :=
    fun h ↦ w795580 (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative Q).natDegree < Nat.find hex :=
    w308868 ▸ Polynomial.natDegree_derivative_lt w795580
  exact Nat.find_min hex hlt ⟨_, hD0, rfl, hD⟩

open WeierstrassCurve

private lemma w104992 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (w362772 j₀ t).map f = w362772 j₀ (f t) := by
  unfold w362772
  split_ifs <;> ext <;> simp [map_ofNat f]

private lemma w010378 (j₀ : ℤ) : (w362772 j₀ (0 : ℂ)).Δ ≠ 0 := by
  unfold w362772
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private noncomputable def w873067 : Polynomial ℂ →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (Polynomial.coeToPowerSeries.ringHom)

private lemma w960773 : Function.Injective w873067 :=
  fun _ _ h ↦ Polynomial.coe_injective ℂ (HahnSeries.ofPowerSeries_injective h)

private lemma w797168 (j₀ : ℤ) :
    w529820 ℂ j₀ =
      (w362772 j₀ (Polynomial.X : Polynomial ℂ)).map w873067 := by
  rw [w104992]
  simp [w873067, w529820, HahnSeries.ofPowerSeries_X]

private lemma w583072 (j₀ : ℤ) : (w529820 ℂ j₀).Δ ≠ 0 := by
  rw [w797168, WeierstrassCurve.map_Δ]
  refine (map_ne_zero_iff _ w960773).mpr fun h ↦ w010378 j₀ ?_
  have h0 := congrArg (Polynomial.evalRingHom (0 : ℂ)) h
  rw [← WeierstrassCurve.map_Δ, w104992, map_zero] at h0
  simpa using h0

open Classical in
private lemma w046021 (hR : w231652) (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (w729210 : 5 ≤ p) (Q : (w529820 ℂ j₀).toAffine.Point) (hQ : Q ≠ 0)
    (hpQ : p • Q = 0) :
    ∃ ξ : ℂ⟦X⟧, Q.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ ξ ∧
      Polynomial.aeval ξ ((w362772 j₀ (Polynomial.X : Polynomial ℂ)).preΨ p) = 0 := by
  set W := w362772 j₀ (Polynomial.X : Polynomial ℂ) with hW
  set Ψ := W.preΨ p with hΨ
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : LaurentSeries ℂ) ≠ 0 := by
    rw [← map_natCast w873067]
    exact (map_ne_zero_iff _ w960773).mpr (by exact_mod_cast hp.ne_zero)
  have w432456 := (hR (LaurentSeries ℂ) (w529820 ℂ j₀) Q p (w583072 j₀) hodd
    hpL hQ).mp hpQ
  set W' := w362772 j₀ (X : ℂ⟦X⟧) with hW'
  have w763229 : W'.map (HahnSeries.ofPowerSeries ℤ ℂ) = w529820 ℂ j₀ := by
    rw [hW', w104992, HahnSeries.ofPowerSeries_X]
  have hpS : (p : ℂ⟦X⟧) ≠ 0 := by
    rw [← map_natCast (C : ℂ →+* ℂ⟦X⟧)]
    exact (map_ne_zero_iff _ (C_injective)).mpr (by exact_mod_cast hp.ne_zero)
  have hlead : (W'.preΨ p).leadingCoeff = (p : ℂ⟦X⟧) := by
    rw [W'.leadingCoeff_preΨ (n := p) (by exact_mod_cast hpS)]
    have w713276 : ¬ Even p := Nat.not_even_iff_odd.mpr hodd
    simp [w713276]
  have hmonic : (Polynomial.C (C ((p : ℂ)⁻¹)) * W'.preΨ p).Monic := by
    refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [hlead, ← map_natCast (C : ℂ →+* ℂ⟦X⟧), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), map_one]
  have halg : algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ :=
    RingHom.ext fun y ↦ by rw [LaurentSeries.coe_algebraMap]
  have hint : IsIntegral ℂ⟦X⟧ (Q.xRep 0) := by
    refine ⟨_, hmonic, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, halg, ← Polynomial.eval_map,
      ← WeierstrassCurve.map_preΨ, w763229, w432456, mul_zero]
  obtain ⟨ξ, hξ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [halg] at hξ
  refine ⟨ξ, hξ.symm,
    (HahnSeries.ofPowerSeries_injective : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ)) ?_⟩
  rw [map_zero, ← w432456, ← hξ, w797168, WeierstrassCurve.map_preΨ,
    Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

private lemma w685608 (hR : w231652) :
    w103207 := by
  classical
  intro j₀ p T x₁ _ hp w729210 w472461 _ k w532320 hkp
  have hQ : k • T ≠ 0 := by
    intro h
    have := Nat.le_of_dvd w532320 (w472461 ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
    omega
  have hpQ : p • (k • T) = 0 := by
    rw [smul_comm, ← w472461, addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨ξ, hξ, w432456⟩ := w046021 hR j₀ p hp w729210 (k • T) hQ hpQ
  have hΨ : (w362772 j₀ (Polynomial.X : Polynomial ℂ)).preΨ p ≠ 0 :=
    WeierstrassCurve.preΨ_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨f, hf, w484438⟩ := w869805 _ hΨ ξ w432456
  exact ⟨f, hf, by rw [hξ, w484438]⟩

theorem w303776 : w103207 :=
  w685608 (w020425 w932888)

end w387988
