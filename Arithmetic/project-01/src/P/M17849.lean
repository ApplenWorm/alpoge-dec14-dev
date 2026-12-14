import P.M21129
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace w675311.w776185
namespace w769078
variable {n N : ℕ} {y v : E n}

theorem w087324 {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => w530770 (f z) (g z)) (w530770 f' (g y) + w530770 (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem w984180 {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem w790584 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem w694300 {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem w416747 (c : ℂ) (a b : E N) : w530770 (c • a) b = star c * w530770 a b := by rw [w530770, w530770, star_smul, smul_dotProduct, smul_eq_mul]
theorem w179739 (c : ℂ) (a b : E N) : w530770 a (c • b) = c * w530770 a b := by rw [w530770, w530770, dotProduct_smul, smul_eq_mul]
theorem w394187 (a b b' : E N) : w530770 a (b + b') = w530770 a b + w530770 a b' := dotProduct_add _ _ _
theorem w488959 (a b b' : E N) : w530770 a (b - b') = w530770 a b - w530770 a b' := dotProduct_sub _ _ _
theorem w991100 {p : E n → E N} (h : w566318 p y) : w530770 (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : w530770 x x ≠ 0) : w815918 x a b = (w530770 b a * w530770 x x - w530770 x a * w530770 b x) / w530770 x x ^ 2 := by
  rw [w815918]; field_simp
end w769078
open w769078

theorem w714207 : w313805 → w906708 := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, w942729, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, w566318 p z → ∀ a, w530770 (fderiv ℂ p z a) (Y z - fderiv ℂ p z (w142141 p Y z)) * w530770 (p z) (p z) -
      w530770 (p z) (Y z - fderiv ℂ p z (w142141 p Y z)) * w530770 (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (w991100 hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (w991100 hz))
  have hw := ((w942729 (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (w790584 hY v) (w694300 (w790584 hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (w984180 (w087324 (g := fun z => Y z - fderiv ℂ p z (w142141 p Y z)) (w790584 hq v) (hV v)) (w087324 (w790584 hp.1 v) (w790584 hp.1 v)))
      (w984180 (w087324 (g := fun z => Y z - fderiv ℂ p z (w142141 p Y z)) (w790584 hp.1 v) (hV v)) (w087324 (w790584 hq v) (w790584 hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have w456038 := key u
  have w475049 := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have w464246 : v034485 (fderiv ℝ (w142141 p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (w142141 p Y) y u + I • fderiv ℝ (w142141 p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (w991100 hp), clear (w991100 hp), w464246]
  congr 1
  generalize Y y - fderiv ℂ p y (w142141 p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, w416747, w179739, w394187, w488959,
    star_def, conj_I] at w456038 w475049 ⊢
  refine mul_left_cancel₀ (w991100 hp) ?_
  have w399631 := I_mul_I
  grind

end w675311.w776185
