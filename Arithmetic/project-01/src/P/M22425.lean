import P.M91874
import P.M01430
import P.M60898
import P.M51961

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace w675311.w776185
namespace v972529
variable {n : ℕ} {Z X : w990568 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : w289150 n Z.M} {c' d' : w289150 n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : w608761 f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem w623332 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : w608761 f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem w486100 {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem w882759 (h : z ∈ c.source) : v807956 ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem w264126 (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem w528749 (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.w499379 z, X.w499379 _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem w129223 (hc : z ∈ c.source) (hd : z ∈ d.source) : v807956 ψ c c' =ᶠ[𝓝 (c z)] v807956 ψ d c' ∘ (d ∘ c.symm) := by
  refine w486100 hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem w889255 (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    v807956 ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ v807956 ψ c c' := by
  refine w486100 hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem w422065 (C : v285448) (hc : w660551 c) (h : z ∈ c.source) : w368574 (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem w683317 (C : v285448) (hc : w660551 c) (hd : w660551 d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (v511422 (toP c (c z))).det = (v511422 (toP d (d z))).det * (v511422 (v159054 c d (c z))).det := by
  obtain ⟨a1, -, -, w560602, -⟩ := C.D1 n Z
  obtain ⟨-, -, w462446, -, -, w355749⟩ := w560602 c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(w355749 hc hd).1, ?_⟩
  rw [w462446, ((C.w400965 n).1 _ (w422065 C hd h2)).2.2.1, Matrix.det_mul]

theorem w088230 (C : v285448) {f : E n → E n} {y : E n} (h : w608761 f y) :
    DifferentiableAt ℂ (fun y => (v511422 (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact w525505.w083718 ((C.w160042 _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem w301269 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (v807956 ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (v807956 ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (v807956 ψ c d') (c z) :=
    (hd'.comp (c z) (w683317 C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (w129223 h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (v807956 ψ c d' (c z)) := by
    rw [w882759 h.2.2.1]; exact (w683317 C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (w889255 hψ.1 h.2.2.1 p.2.2.2)

theorem w499379 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) : w608761 (v807956 ψ c c') (c z) :=
  w623332 h.2.2.1 ((w264126 hψ.1 h).mono fun _ q => w301269 C hψ q)

theorem w263984 (C : v285448) (hψ : v607959 ψ F) (z : Z.M) : w368574 (v797047 ψ z) := fun v => w715224.v957874 (w301269 C hψ (w528749 ψ z)) v

theorem w446696 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (v807956 ψ d d') (d z) ∘L v159054 c d (c z) = v159054 c' d' (c' (ψ z)) ∘L fderiv ℝ (v807956 ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (v807956 ψ d d') (fderiv ℝ (v807956 ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((w301269 C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (v159054 c d (c z)) (c z) :=
    ((w683317 C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (w129223 h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (v159054 c' d' (c' (ψ z))) (v807956 ψ c c' (c z)) := by
    rw [w882759 h.2.2.1]; exact ((w683317 C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (v807956 ψ c c') (fderiv ℝ (v807956 ψ c c') (c z)) (c z) := ((w301269 C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (w889255 hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem w202330 (h : z ∈ c.source) : toP c (c z) = v159054 c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem v233583 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) :
    v797047 ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (v807956 ψ c c') (c z) := by
  rw [w202330 h.2.2.1, w202330 h.2.2.2]
  exact w446696 C hψ h (w528749 ψ z)

def w353116 (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : w289150 n Z.M) (c' : w289150 n X.M) (y : E n) : ℂ :=
  (v511422 (toP c' (v807956 ψ c c' y))).det * F (c.symm y)

theorem w645726 (h : z ∈ c.source) : w353116 ψ F c c' (c z) = (v511422 (toP c' (c' (ψ z)))).det * F z := by
  unfold w353116
  rw [w882759 h, c.left_inv h]

theorem w340690 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (w353116 ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (w353116 ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (w683317 C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : w608761 (d' ∘ c'.symm) (c' (ψ z)) := w623332 h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (w683317 C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (v511422 (fderiv ℝ (d' ∘ c'.symm) y)).det) (v807956 ψ c c' (c z)) := by
    rw [w882759 h.2.2.1]; exact w088230 C h2
  refine (h1.mul (h3.comp (c z) (w301269 C hψ h))).congr_of_eventuallyEq (w486100 h.2.2.1 ?_)
  filter_upwards [w264126 hψ.1 h, w264126 hψ.1 p] with x q r
  show w353116 ψ F c c' (c x) = w353116 ψ F d d' (d (c.symm (c x))) * (v511422 (v159054 c' d' (v807956 ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, w645726 q.2.2.1, w645726 r.2.2.1, w882759 q.2.2.1, (w683317 C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem w400169 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) : (v511422 (toP c (c z))).det * (F z * (v511422 (v797047 ψ z)).det) =
    w353116 ψ F c c' (c z) * (v511422 (fderiv ℝ (v807956 ψ c c') (c z))).det := by
  have k : (v511422 (v797047 ψ z ∘L toP c (c z))).det = (v511422 (toP c' (c' (ψ z)) ∘L fderiv ℝ (v807956 ψ c c') (c z))).det := by
    rw [v233583 C hψ h]
  rw [((C.w400965 n).1 _ (w263984 C hψ z)).2.2.1, ((C.w400965 n).1 _ (w422065 C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [w645726 h.2.2.1]
  linear_combination F z * k

theorem top (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) :
    w608761 (w229792 (fun z => F z * (v511422 (v797047 ψ z)).det) c) (c z) := by
  refine w623332 h.2.2.1 ((w264126 hψ.1 h).mono fun x q => ?_)
  refine ((w340690 C hψ q).mul (w088230 C (w499379 C hψ q))).congr_of_eventuallyEq (w486100 q.2.2.1 ((w264126 hψ.1 q).mono fun x' r => ?_))
  show (v511422 (toP c (c x'))).det * (F (c.symm (c x')) * (v511422 (v797047 ψ (c.symm (c x')))).det) =
    w353116 ψ F c c' (c x') * (v511422 (fderiv ℝ (v807956 ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact w400169 C hψ r

theorem w092944 : v511422 (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [v511422, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem v987712 {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem v046139 (C : v285448) (G : w451715 n V) (hψ : v607959 ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.w033410 n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (w646849 X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : w427199 n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (w646849 X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := w646849 X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => w353116 ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := w353116 ψ F c c') (w340690 C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖w353116 ψ F c c' (c x)‖ ^ 2 / (w646849 X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.w400965 n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [w264126 hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, w568345⟩ := (C.w400965 n).1 _ (w422065 C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [w645726 q.2.2.1, w646849, c'.left_inv q.2.2.2, (w568345 _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : v285448) (G : w451715 n V) (hψ : v607959 ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((v511422 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (v807956 ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (w255332 c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, w393090⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (v511422 (toP c' (c' (ψ z)))).det * (v511422 (w255332 c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.w400965 n).1 _ l.1).2.2.1, i, w092944, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (v797047 ψ z) = G.Γ (fderiv ℝ (v807956 ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, v233583 C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (v797047 ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (v807956 ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((v511422 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (v807956 ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (w255332 c' (c' (ψ z))) G.top)))
  have sc : (v511422 (toP c' (c' (ψ z)))).det * F z * (v511422 (w255332 c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, w451715.over, map_smul, k', (w393090 _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem w566256 (C : v285448) (G : w451715 n V) (hc : w660551 c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, w645109 ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.w745287 (G.w554305 l) c') (c' x) ∧
      G.w317159 (fun y => G.w745287 (G.w554305 l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, w823203, -⟩ := C.w033410 n V G X
  have w942729 := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.w745287 (G.w554305 []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' w942729 y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (v575289.w632751 G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [w451715.w317159, v024928]
  | cons ν l ih =>
    intro x hx
    obtain ⟨w674330, w399631⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, w492572, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, v113175 ν c' W x := ⟨_, (C.w525505 n X c0 c' x h0.1 hc h0.2.1 hx).1 ν w492572 h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.w554305 (ν :: l) = (fun x => G.w076561 (ν x)) * G.w554305 l := funext fun x => by simp [w451715.w554305]
    have e : G.w745287 (G.w554305 (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.w076561 (fderiv ℝ W y) * G.w745287 (G.w554305 l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' w942729 y hy).1 _).2.2, ((w823203 c' hc y hy).2.2.2.2.2.2.1 ν).1, (v575289.w342984 G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.w076561 (fderiv ℝ W y)) (c' x) := (v575289.w120805 G).contDiffAt.comp _ (v575289.v460242 w)
    refine ⟨(s1.mul w674330).congr_of_eventuallyEq e,
      (v575289.w632751 G (f' := fun y => G.w076561 (fderiv ℝ W y) (G.w745287 (G.w554305 l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.w926895 n V G _ _ (v987712 G.top w674330)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [w399631, map_zero])

end v972529

theorem w592435 : v285448 → w750898 := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.w499379 z, mem_chart_source _ z, v972529.top C hψ (v972529.w528749 ψ z)⟩, v972529.w263984 C hψ,
    continuous_iff_continuousAt.2 fun z => v972529.v046139 C G hψ (v972529.w528749 ψ z), fun c c' z h => ⟨v972529.w499379 C hψ h,
      v972529.w623332 h.2.2.1 ((v972529.w264126 hψ.1 h).mono fun x q => v972529.w340690 C hψ q), v972529.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨v972529.v987712 G.top (v972529.w566256 C G h.2.1 l hl x hx).1, (v972529.w566256 C G h.2.1 l hl x hx).2⟩

end w675311.w776185
