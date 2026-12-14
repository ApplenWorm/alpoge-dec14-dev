import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

variable {N n : ℕ}

private lemma w485172 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    w292380 (fun z => f z + a * h z) y v = w292380 f y v + a * w292380 h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have w420040 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, w420040] with z hfz w827268
    rw [fderiv_fun_add hfz (w827268.const_mul a), fderiv_const_mul w827268]
  have w641150 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have w954294 : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have w629084 : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := w954294.const_smul a
  unfold w292380
  rw [heq.fderiv_eq, fderiv_fun_add w641150 w629084, fderiv_fun_const_smul w954294]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma w310372 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : w292380 f y v = w292380 h y v := by
  unfold w292380
  rw [hfh.fderiv.fderiv_eq]

private lemma w904846 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    w292380 (fun z => f z + b) y v = w292380 f y v := by
  unfold w292380
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma w438637 {k : ℕ} : ContDiff ℝ ∞ (v376252 : (Fin k → v506607 N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → v506607 N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → v506607 N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (v506607 N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (v506607 N) b)
  have w557112 : ContDiff ℝ ∞ fun B : Fin k → v506607 N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp w557112

private lemma w069511 : ContDiff ℝ ∞ (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma w207229 {χ : v506607 n → v506607 N} {U : Set (v506607 n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : v506607 n} (ht : t ∈ U) : AnalyticAt ℂ (w926074 χ) t := by
  rw [show w926074 χ = fun x i => w926074 χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [w926074] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (v506607 N) (w984732 j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (v506607 N) (w984732 j)).analyticAt _ |>.comp h1
    simpa [w926074] using h2

private lemma w278309 (hL : w566298) (hG : w915377) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    w292380 (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → v506607 1 := fun z _ => g z with w281082
  have w118007 : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have w713276 : G y ≠ 0 := fun h => hy (congrFun h 0)
  have w654061 : ContDiff ℝ 2 (w142498 : v506607 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : w142498 (G y) ≠ 0 := by simp [w142498, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (w142498 x)) (G y) := w654061.contDiffAt.log hpos
  have w990265 : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : v506607 1 => Real.log (w142498 x)) ∘ G := by
    funext z; simp [w142498, G]
  rw [w990265, hL.2.1 E (v506607 1) (fun x => Real.log (w142498 x)) G y v hcd w118007, ((hG 1 0).2 (G y) w713276).2 _ |>.1]
  simp only [w189011, w142498, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring


private lemma w274650 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → v506607 N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma w737334 {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N)
    (a : Fin m → ℂ) (c : Fin m → v506607 R) : v279246 σ y (∑ k, a k • c k) = ∑ k, a k • v279246 σ y (c k) := by
  funext l
  simp only [v279246, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma w404297 (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → v506607 N} {c : E → Fin n → v506607 C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.v157218 (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.v157218] using w274650 hX (C.euler a)
  · simp only [Pair.v157218, Fin.cons_succ, v279246]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (w274650 hX _)

private lemma w071899 (hG : w915377) (C : Pair N n) {y : v506607 N} {c : Fin n → v506607 C.R}
    (D : v506607 n →L[ℂ] v506607 N) (hc : C.v359387 y c) (hD : ∀ j, v279246 C.field y (c j) = D (w984732 j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.v359387 y (fun j => ∑ k, M j k • c k) ∧ (∀ j, v279246 C.field y (∑ k, M j k • c k) = D (M j)) ∧
      v376252 (C.v157218 y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * v376252 (C.v157218 y c) := by
  have w696391 : ∀ i, D (M i) = ∑ k, M i k • D (w984732 k) := by
    intro i
    have : M i = ∑ k, M i k • w984732 k := by
      ext l
      simp [w984732, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have w895817 : C.v157218 y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.v157218 y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.v157218, Fin.sum_univ_succ]
    · simp [M', Pair.v157218, Fin.sum_univ_succ, w737334]
  have w557112 : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, w745081⟩ := (hG C.P (n + 1)).1 (C.v157218 y c)
  have w156420 : v376252 (C.v157218 y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * v376252 (C.v157218 y c) := by
    rw [w895817, w745081 M', w557112]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, w156420⟩
  · have h0 : 0 < v376252 (C.v157218 y c) := hpos.2 hc.2
    have w646646 : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [w156420]; positivity)
  · rw [w737334, w696391]
    simp only [hD]

private lemma w961298 {C : w109341 N n} {δ D : ℝ} {z : v506607 N} (hD : ∀ φ, C.w570344 δ φ → -D ≤ φ z)
    {φ : v506607 N → ℝ} (hφ : C.w570344 δ φ) : C.w034933 δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma w119892 (hS : w733850) {C : w109341 N n} {δ D : ℝ} (hn : 0 < n) {z : v506607 N}
    (hD : ∀ φ, C.w570344 δ φ → -D ≤ φ z) : -D ≤ C.w034933 δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma w822137 (hS : w733850) {C : w109341 N n} {δ : ℝ} (hn : 0 < n) (z : v506607 N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.w570344 δ φ ∧ φ z < C.w034933 δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.w570344 δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩


private def w555801 (C : Pair N n) (δ : ℝ) (χ : v506607 n → v506607 N) (c : v506607 n → Fin n → v506607 C.R)
    (g : v506607 n → ℂ) (s : v506607 n) : ℝ :=
  (1 + δ) * Real.log (v376252 (C.v157218 (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (w142498 (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  unfold w142498
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma w364963 (hG : w915377) {C : Pair N n} {δ : ℝ} {U : Set (v506607 n)}
    {χ : v506607 n → v506607 N} {c : v506607 n → Fin n → v506607 C.R} {g : v506607 n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : v506607 n} (hs : s ∈ U)
    (hb : C.v359387 (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (w555801 C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.v157218 (χ s) (c s)) s :=
    ((w404297 C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have w822889 : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have w156420 : 0 < v376252 (C.v157218 (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have w654061 : 0 < w142498 (χ s) := w584023 hb.1.1
  unfold w555801
  exact ((contDiffAt_const.mul ((w438637.contDiffAt.comp s hV).log w156420.ne')).sub
    (contDiffAt_const.mul ((w069511.contDiffAt.comp s hX).log w654061.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s w822889).log (by simp [hgs])))

private lemma w072956 (hL : w566298) (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {U : Set (v506607 n)} {χ : v506607 n → v506607 N} {c : v506607 n → Fin n → v506607 C.R} {g : v506607 n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.v359387 (χ t) (c t) ∧ g t ≠ 0) {φ : v506607 N → ℝ} (hφ : v935088 φ)
    {ψ' : v506607 n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : v506607 n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + w555801 C.toPair δ χ c g s = ψ' s) (v : v506607 n) :
    C.v489398 δ φ (χ t₀) (fderiv ℂ χ t₀ v) = w292380 ψ' t₀ v := by
  set L : ℂ → v506607 n := fun ζ => t₀ + ζ • v with w842274
  have w531587 : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have w262360 : L 0 = t₀ := by simp [w842274]
  have w546845 : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have w788170 : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := w531587.continuousAt.tendsto; rwa [w262360] at this
  have w238886 : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← w262360] at this; exact this.comp w531587
  have w916902 : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← w262360] at this; exact this.comp w531587
  have w361157 : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.v359387 ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [w788170 (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, w052155⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 w238886 w916902 w361157
  have w966046 : (χ ∘ L) 0 = χ t₀ := by simp [w262360]
  have w311473 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have w376265 : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (w376265.comp_hasDerivAt_of_eq 0 w546845 w262360.symm).deriv
  rw [w966046, w311473] at w052155
  rw [← w052155]
  have hloc : (fun ζ => C.w102475 δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [w788170 heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.w102475] at hζ ⊢
    unfold w555801 at hζ
    linarith
  have w977443 : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← w262360] at this; exact this.comp w531587
  have w570257 : (g ∘ L) 0 ≠ 0 := by simpa [w262360] using (hfr t₀ ht₀).2
  have w100110 : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (w531587.contDiffAt.restrict_scalars ℝ)
  have w203211 : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (w977443.contDiffAt.restrict_scalars ℝ)
  rw [w310372 hloc, w485172 _ w100110 w203211, w278309 hL hG w977443 w570257, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (v506607 n) ψ' L 0 1 (by rw [w262360]; exact hψ'.contDiffAt.of_le (by norm_num)) w531587
  rw [hchain, w262360, w546845.hasFDerivAt.fderiv]
  simp

private lemma w453406 (hL : w566298) (hG : w915377) (hC : w889430) (hE : v651840) (hF : w527779)
    (hS : w733850) (w690640 : w399354) {C : w109341 N n} {δ : ℝ} {U : Set (v506607 n)} {χ : v506607 n → v506607 N}
    {c : v506607 n → Fin n → v506607 C.R} {g : v506607 n → ℂ} {w : v506607 n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.w012146 (χ t) (w926074 χ t) ∧ C.v359387 (χ t) (c t) ∧
      (∀ j, v279246 C.field (χ t) (c t j) = fderiv ℂ χ t (w984732 j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = w555801 C.toPair δ χ c g t + C.w034933 δ (χ t)) {t₀ : v506607 n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.w570344 δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * w142498 (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ v376252 (C.v157218 (χ t₀) (c t₀)))
    {ψ : v506607 n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : w214759 κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨w548378, hb₀, w341762, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.v359387 (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : v506607 n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have w582746 : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : v506607 n → ℝ := fun s => ψ' s - w555801 C.toPair δ χ c g s with hΨ
  have w198739 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact w582746.contDiffAt.sub (w364963 hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
  obtain ⟨φ', w559457, w879187⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) w548378.2.2 w198739
  have w314118 : Ψ t₀ = C.w034933 δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have w961264 : φ' y = C.w034933 δ y := by rw [w879187.self_of_nhds, w314118]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (w879187.and hmax)
  have w000881 : ∀ᶠ z in 𝓝[C.w715738] y, ∀ η > 0, ∃ φ, C.w570344 δ φ ∧ φ z < φ' z + η := by
    have w484628 := ((hC N n C.toCone).2.2 y w548378.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [w484628, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, w963968, w814931⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, w017356⟩ := w822137 hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, w559457.2 a (χ s) ha, w963968]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at w814931
    simp only [hΨ, hψ']
    linarith
  have w557112 : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨w690925, w219288, w475318⟩ := w071899 hG C.toPair (fderiv ℂ χ t₀) hb₀ w341762 M w557112
  have hsup : C.w150587 δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, w690925, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + w555801 C.toPair δ χ c g s = ψ' s := by
        filter_upwards [w879187] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.v489398 δ φ' y (v279246 C.field y (∑ k, M j k • c t₀ k)) = ∑ j, w292380 ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [w219288 j, w072956 hL hG hF hU hχ hc hg hbg w559457 w582746 ht₀ heq (M j)]
            exact w904846 ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [w475318, w961264]
      have hP : 0 ≤ w142498 y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have w354342 : Real.exp (-C.w034933 δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [w119892 hS hn hD])
      have h1 : Real.exp (-C.w034933 δ y) * w142498 y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * w142498 y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right w354342 hP
      have h2 : κ * (Real.exp D * w142498 y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * v376252 (C.v157218 y (c t₀))) := by
        have hG₀ : 0 < v376252 (C.v157218 y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, w017356⟩ := w690640 N n C δ φ' y hn w559457 hsup w000881
  have := w961298 hD hφ
  linarith

theorem w540346 : w104014 := by
  intro hL hG hC hE hF hS w690640 N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.w012146 (χ t) (w926074 χ t) ∧ C.v359387 (χ t) (c t) ∧
      (∀ j, v279246 C.field (χ t) (c t j) = fderiv ℂ χ t (w984732 j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = w555801 C.toPair δ χ c g t + C.w034933 δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.w102475, w555801]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (w555801 C.toPair δ χ c g) t := fun t ht =>
    (w364963 hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have w700477 : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.w570344 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := w700477 t ht
    obtain ⟨φ, hφ, w017356⟩ := w822137 hS hn (χ t) (sub_pos.2 ha)
    have w358694 : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds w358694)).comp (hχ t ht).continuousAt
    have hk : w555801 C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at w017356; linarith
    have w000881 := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [w000881, hD] with s hs w599326
    simp only [Pi.add_apply] at hs
    rw [hw' s w599326.1]
    linarith [w961298 w599326.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := w700477 t ht
    refine ⟨w555801 C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (w555801 C.toPair δ χ c g t)))]
      with s w599326 hs
    rw [hw' s w599326.1]
    linarith [w119892 hS hn w599326.2]
  · intro t ht
    obtain ⟨D, hD⟩ := w700477 t ht
    have hG₀ : 0 < v376252 (C.v157218 (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have w654061 : 0 < w142498 (χ t) := w584023 (hfr t ht).1.1.1
    set κ := v376252 (C.v157218 (χ t) (c t)) / (2 * (Real.exp D * w142498 (χ t) ^ ((n + 1) * (C.k + 1)))) with w493070
    have hκ : 0 < κ := by positivity
    have hqt : 0 < v376252 (C.v157218 (χ t) (c t)) - κ * (Real.exp D * w142498 (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have w857107 : κ * (Real.exp D * w142498 (χ t) ^ ((n + 1) * (C.k + 1))) = v376252 (C.v157218 (χ t) (c t)) / 2 := by
        rw [w493070]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => v376252 (C.v157218 (χ s) (c s)) -
        κ * (Real.exp D * w142498 (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (w438637.continuous.continuousAt.comp (w404297 C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((w069511.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, w599326⟩, hsq⟩ := hball hs
    exact w453406 hL hG hC hE hF hS w690640 hn hU hχ hc hg hfr hw' hsU w599326 hκ
      (by simp at hsq; linarith) hψ hmax

end w439130.w772194.v795747
