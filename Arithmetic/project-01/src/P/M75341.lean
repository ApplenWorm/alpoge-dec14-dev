import P.M39739
import P.M23399
import P.M93986
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185
namespace w966159
variable {m n N : ℕ} {J : Type}

theorem v233583 {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : w566318 p₁ (τ y)) (w698502 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    w142141 p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      w142141 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -w142141 p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y w698502.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (w698502.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (w214124.v075571 i _ _).2 fun u => ?_
  have h1 := (w214124.v075571 i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (w214124.v075571 i Y₁ _).1 rfl u
  have h3 := w214124.w200151 (w214124.w210725 (w214124.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize w142141 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize w142141 p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change w214124.w387038 (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem w831843 {G ξ : J → w704041 N} {p Y : E n → E N} {y : E n} (i : w566318 p y) (c : p y ∈ v439092 G)
    (sp : ∀ w, w327731 G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, w327731 G (p y) (Y y) j + eval (p y) (ξ j) = 0) : w698218 G ξ (p y) (Y y - fderiv ℂ p y (w142141 p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (w142141 p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [w327731, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := w214124.v308409 one_ne_zero c.1 (Y y - fderiv ℂ p y (w142141 p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((w214124.v075571 i Y _).1 rfl u)

theorem v113546 {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end w966159

open w966159 in
theorem w758539 : w042025 → w208993 → w598930 → w590407 := by
  intro o pa w855738 σ J J' _ _ p U G G' P hc G₁ g f₁ w412269 hg y w349486 Z ε X ε₁ ψ v μ ν pj w536379 mp w488929 hμ hν
  obtain ⟨w, hw⟩ := w855738 σ J J' p U G G' P hc G₁ g f₁ w412269 hg y w349486 Z ε X ε₁ ψ v μ ν pj w536379 mp w488929 hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ w412269 hg y w349486
  refine ⟨((o.w864864.1 _ _ _ _ _ _ X ε₁ w536379).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : w289150 (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (w219778 σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.w499379 _).1 (Z.w499379 z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.w499379 z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, w019538⟩ : ∃ (c' : w289150 σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (w219778 σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (w536379.w499379 _).1 (X.w499379 (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.w499379 _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ w019538, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y w349486).w715738 ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.w453604 _ _ _ _).1.2 h0.2.1)).1
  have w416359 : w910573 (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have w130284 : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (w488929 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have w735969 : ContinuousAt (w910573 (ψ i) c c') (c z) := by
    rw [ContinuousAt, w416359]
    exact (c'.continuousAt w019538.2.1.1).tendsto.comp w130284
  have w766643 : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := w130284.eventually (w502780.w955998 w019538)
  have w657949 := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have w564880 : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) w657949.1 a0
  have im : w566318 p₁ (w910573 (ψ i) c c' (c z)) := by
    rw [w416359]
    exact w019538.2.1.2.self_of_nhds.1
  obtain ⟨w698502, s, as, w410163⟩ := (o.w237851 _ _ _ p₁ _ _ _ im w564880).1 w735969 w657949.2.1.1 (by
    filter_upwards [hp.2, w766643, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have w338194 : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      w657949.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have w959806 : AnalyticAt ℂ (fun y' => Y₁ (w910573 (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [w416359]; exact w019538.2.2.1) w698502
  have w158012 : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (w910573 (ψ i) c c' y')) (c z) := ((as.inv w410163.self_of_nhds.1).smul w338194).sub w959806
  have w109143 := (o.w237851 _ _ _ p₁ _ _ _ im w158012).2 w698502 (by
    filter_upwards [hp.2, w766643, e1, w410163, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (w502780.v833398 w536379.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (w109143.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, w766643, e1, w410163.eventually_nhds, hY.2.2.2, w698502.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r w698502 as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (w831843 a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [v113546 (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (v233583 (τ := w910573 (ψ i) c c') Y₁ (w142141 p₀ Y y') _ l.2.1.2.self_of_nhds.1 w698502 as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (w910573 (ψ i) c c') y' (-w142141 p₀ Y y') + -w142141 p₁ Y₁ (w910573 (ψ i) c c' y')) t.symm

end w675311.w776185
