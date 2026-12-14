import P.M29234
import P.M02929
import P.M20704
import P.M08910
import P.M21546

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810138.v028199.w387038

noncomputable section

open Filter Topology w211692.F w211692.w026710 w211692.w026710.w148827 w211692.F.w075704 w211692.GL.w071433

def v734540 {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w876608 {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    v734540 κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem w260219 {N ℓ : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} (hT : Tendsto T w947202 atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : w670009 T S (fun m y => a m + L m y.1) := by
  classical
  refine w581404 w709534 hT (w212382 w830794 w409155 hT a) ?_
  refine w298013 (w975280 w709534 w830794 w409155 hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => w161760 w830794 hT _ (w147209 w409155 hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem w528053 {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : w211692.GL.w355979 T) {S : v623521 N ℓ} (hB : Base T S)
    (w065344 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => w221971 (w065344 m j)) w947202 (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      w662836 S (fun m x => w435135 T m < ((w065344 m + (L x.1 + v734540 κ' x.2)) j).im)) :
    w670009 T S (fun m x => φ (w745872 (w065344 m + (L x.1 + v734540 κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : w478944 ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else w221971 (w065344 m j) - qs j
      c := fun m i => w221971 (w065344 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      w427085 := fun _ _ => Complex.exp_ne_zero _
      w378891 := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * w221971 (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, w242119⟩ := hB
    have w463900 : Tendsto (fun m => Real.log (T m)) w947202 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [w242119, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      w463900.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m w536209 hIm w169742
    intro x hx
    have w857782 : 1 ≤ T m := hT.2 m
    have w735590 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg w735590.le _)]
    intro i
    show ‖w221971 (w065344 m (e.symm i).1) * w221971 (v734540 κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← w232222, w682405, Real.rpow_def_of_pos w735590, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (w536209 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by linarith))
    have w788170 : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have w930499 := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, w435135] at w930499
    exact w677217 _ _ _ _ _ _ (norm_nonneg _) w788170 w169742 (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, w849857]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (w467605 ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact w020111 _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (w017040 _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show w221971 (w065344 m j + (L y.1 j + v734540 κ' y.2 j)) =
      (if h : P j then π.v885041 m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * w221971 (L y.1 j)
    rw [w232222, w232222]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [w478944.v885041, π, Equiv.symm_apply_apply, w876608]
      ring
    · rw [dif_neg h]
      simp [π, h, w876608, (h1 j h).1, w849857]

structure w688233 (M : v827334) (β L : Type) where
  T : ℕ → ℝ
  g : w282877 M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  w765278 : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace w688233

variable {M : v827334} {β L : Type} [Fintype β] [Fintype L] (cd : w688233 M β L) (x0 : ℕ → X M.K 0)

abbrev w529675 : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def w417231 : ℕ := Fintype.card cd.w529675

def w986635 : cd.w529675 ≃ Fin cd.w417231 := Fintype.equivFin _

def w353116 : cd.w529675 → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => v734540 cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (v734540 cd.μ' x.1) l

def v602423 (m : ℕ) (x : X M.K 0) : X cd.w417231 cd.ℓ :=
  (fun q => cd.w353116 (cd.w986635.symm q) m x - cd.w353116 (cd.w986635.symm q) m (x0 m), v734540 cd.μ' x.1)

def v504839 : (Fin cd.w417231 → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.w986635 (Sum.inr (Sum.inl i))

def w603763 : (Fin cd.w417231 → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.w986635 (Sum.inr (Sum.inr i))

def w284914 (m : ℕ) (y : X cd.w417231 cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.w986635 (Sum.inl e))

def w480404 (m : ℕ) : Fin M.K → ℂ := v734540 cd.κ (v734540 cd.μ (x0 m).1)

def w982633 : X cd.w417231 cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((v734540 cd.κ).comp cd.v504839).comp (LinearMap.fst ℂ _ _) + (v734540 cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.w417231 cd.ℓ) : Fin M.K → ℂ :=
  cd.w480404 x0 m + (v734540 cd.κ (cd.v504839 y.1) + v734540 cd.κ' y.2)

def w745081 (m : ℕ) : X cd.w417231 cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.w603763.comp (LinearMap.fst ℂ _ _)

def v750528 (m : ℕ) : Fin cd.r → ℂ := cd.B m (v734540 cd.μ' (x0 m).1)

def w014357 (m : ℕ) (t : Fin cd.w417231 → ℂ) : Fin M.K → ℂ :=
  cd.w480404 x0 m + v734540 cd.κ' (cd.ρ m (cd.v750528 x0 m)) +
    (v734540 cd.κ (cd.v504839 t) + v734540 cd.κ' (cd.ρ m (cd.w603763 t)))

def w605166 : M.ι ⊕ β ⊕ L → ℕ → X cd.w417231 cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.w284914 x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.w284914 x0 m y) (cd.w014357 x0 m y.1)) (cd.w765278 m l)

def w196953 : v514832 M where
  w417231 := cd.w417231
  ℓ := cd.ℓ
  w342662 := cd.r
  w173738 := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.v602423 x0
  w334975 := cd.w284914 x0
  zeta := cd.zeta x0
  f := fun q => cd.w605166 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.w745081
  eg := fun e => cd.w986635 (Sum.inl e)
  w586492 := fun m => cd.g m (x0 m)
  w271790 := cd.μ'

omit [Fintype β] [Fintype L]

theorem w650662 (m : ℕ) (y : X cd.w417231 cd.ℓ) : cd.w745081 m y = cd.B m y.2 - cd.w603763 y.1 := rfl

theorem w688875 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.w284914 x0 m (cd.v602423 x0 m x) = w519884 (cd.g m x) := by
  funext e
  have w404670 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [w284914, v602423, Equiv.symm_apply_apply, w353116, w519884]
  field_simp
  ring

theorem w174865 (m : ℕ) (x : X M.K 0) :
    cd.v504839 (cd.v602423 x0 m x).1 = v734540 cd.μ x.1 - v734540 cd.μ (x0 m).1 := by
  funext i
  simp [v504839, v602423, w353116, LinearMap.funLeft_apply]

theorem w465627 (m : ℕ) (x : X M.K 0) :
    cd.w603763 (cd.v602423 x0 m x).1 = cd.B m (v734540 cd.μ' x.1) - cd.v750528 x0 m := by
  funext i
  simp [w603763, v602423, w353116, v750528, LinearMap.funLeft_apply]

theorem w547990 (w554030 : ∀ z, v734540 cd.κ (v734540 cd.μ z) + v734540 cd.κ' (v734540 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.v602423 x0 m x) = x.1 := by
  rw [zeta, w174865, w480404, map_sub]
  conv_rhs => rw [← w554030 x.1]
  show _ + (_ + v734540 cd.κ' (v734540 cd.μ' x.1)) = _
  abel

theorem w041919 (m : ℕ) (x : X M.K 0) : cd.w745081 m (cd.v602423 x0 m x) = cd.v750528 x0 m := by
  rw [w650662, w465627]
  show cd.B m (v734540 cd.μ' x.1) - _ = _
  abel

theorem w509710 (m : ℕ) (y : X cd.w417231 cd.ℓ) (hh : cd.w745081 m y = cd.v750528 x0 m) :
    cd.zeta x0 m y = cd.w014357 x0 m y.1 + v734540 cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [w014357, zeta, ← hh, w650662]
  simp only [map_sub]
  abel

theorem w770439 (w554030 : ∀ z, v734540 cd.κ (v734540 cd.μ z) + v734540 cd.κ' (v734540 cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.w014357 x0 m (cd.v602423 x0 m x).1 = x.1 + v734540 cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.w509710 x0 m _ (cd.w041919 x0 m x)
  rw [cd.w547990 x0 w554030] at e1
  generalize cd.v602423 x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem w334496 (hT : Tendsto cd.T w947202 atTop) (S : v623521 cd.w417231 cd.ℓ) (e : M.ι) :
    w670009 cd.T S (fun m y => cd.w284914 x0 m y e) :=
  w581404 w709534 hT (w212382 w830794 w409155 hT _)
    (w161760 w830794 hT _ (w147209 w409155 hT _))

theorem w177407 (hT : Tendsto cd.T w947202 atTop) (S : v623521 cd.w417231 cd.ℓ) (j : Fin M.K) :
    w670009 cd.T S (fun m y => cd.w014357 x0 m y.1 j) := by
  refine w298013 (w260219 hT (fun m => (cd.w480404 x0 m + v734540 cd.κ' (cd.ρ m (cd.v750528 x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((v734540 cd.κ).comp cd.v504839 + ((v734540 cd.κ').comp (cd.ρ m)).comp cd.w603763))) ?_
  funext m y
  simp only [w014357, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem w256004 (hT : Tendsto cd.T w947202 atTop) (S : v623521 cd.w417231 cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.w765278 m l).totalDegree ≤ δ) (l : L) :
    w670009 cd.T S (cd.w605166 x0 (Sum.inr (Sum.inr l))) := by
  refine w298013 (w486158 w709534 w647006 w830794 w409155 hT
    (fun k m y => Sum.elim (cd.w284914 x0 m y) (cd.w014357 x0 m y.1) k) ?_ (fun m => cd.w765278 m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.w334496 x0 hT S e
  · exact cd.w177407 x0 hT S j

theorem w255389 (hT : Tendsto cd.T w947202 atTop) : ∃ C : ℝ, ∀ᶠ m in w947202, ∃ (w065344 : Fin M.K → ℂ)
    (w061356 : X cd.w417231 cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = w065344 + w061356 x) ∧
      ∀ x, ‖w061356 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.w982633‖] with m hm
  refine ⟨cd.w480404 x0 m, cd.w982633, fun x => by simp [zeta, w982633], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.w982633).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem w199536 (w857782 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', v734540 cd.κ u + v734540 cd.κ' E = v734540 cd.κ u' + v734540 cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.w417231 cd.ℓ) (hh : cd.w745081 m y = cd.w745081 m y₀)
    (hg : cd.w284914 x0 m y = cd.w284914 x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have w404670 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := w857782 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.w986635.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold w284914 at this
    exact mul_left_cancel₀ w404670 (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.w650662, cd.w650662, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.w417231 cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.w745081 m y - cd.w745081 m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.w603763 (y.1 - y'.1) + (cd.w745081 m y - cd.w745081 m y') := by
    rw [cd.w650662, cd.w650662, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem v997628 (w637352 : ∀ u E, v734540 cd.μ' (v734540 cd.κ u + v734540 cd.κ' E) = E) (m : ℕ) (y : X cd.w417231 cd.ℓ) :
    y.2 = v734540 cd.μ' (cd.zeta x0 m y) := by
  have := w637352 (v734540 cd.μ (x0 m).1 + cd.v504839 y.1) y.2
  rw [map_add (v734540 cd.κ), add_assoc] at this
  exact this.symm

theorem w837056 (w414016 : w211692.GL.w355979 cd.T) (w554030 : ∀ z, v734540 cd.κ (v734540 cd.μ z) + v734540 cd.κ' (v734540 cd.μ' z) = z)
    (S : v623521 cd.w417231 cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (w846735 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (w828021 : ∀ᶠ m in w947202, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in w947202, w435135 cd.T m < ((x0 m).1 j).im) ∧
      w662836 S (fun m y => w435135 cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (w745872 '' 𝔉), AnalyticAt ℂ φ q) :
    w670009 cd.T S (fun m y => φ (w745872 (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => w745872 (x0 m).1) w947202 (𝓝 qs) := by
    have w000881 : ∀ᶠ m in w947202, w745872 (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [w828021] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖w221971 ((x0 m).1 j)‖ ≤ 1
      rw [w682405, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (w846735 _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => w745872 (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr w000881))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (w745872 '' 𝔉) :=
    mem_closure_of_tendsto hqs (w828021.mono fun m hm => ⟨_, hm, rfl⟩)
  refine w528053 w414016 hbase (cd.w480404 x0) ((v734540 cd.κ).comp cd.v504839) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (w554030 (x0 m).1) j
    rw [Pi.add_apply, w876608 cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show w221971 ((x0 m).1 j) = w221971 (v734540 cd.κ (v734540 cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have w463900 : Tendsto (fun m => w435135 cd.T m) w947202 atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp w414016.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp w463900)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖w221971 ((x0 m).1 j)‖ ≤ Real.exp (-w435135 cd.T m)
    rw [w682405, Real.exp_le_exp]
    nlinarith [w189106 cd.T m, Real.pi_gt_three]

end w688233

theorem w258419 {K : ℕ} {T : ℕ → ℝ} (w857782 : ∀ m, 1 ≤ T m) {S : v623521 K 0} {c : ℝ}
    (w795422 : w662836 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ w211692.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in w947202, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have w022006 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (w857782 m) hη.le
  have hL : μ ∈ w211692.GL.w683389 T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, w795422] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have w795422 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have w588651 : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [w022006 m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [w795422, w588651]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := w022006 m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem w916490 {K : ℕ} {T : ℕ → ℝ} (hT : w211692.GL.w355979 T) {S : v623521 K 0} (w886819 : w524132 T S)
    (hMax : w211692.GL.w486910 T S) (w588651 : w662836 S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : v623521 K 0, w538744 S' S ∧ w524132 T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ w211692.GL.Loc T S →
        w662836 S' (fun m x => w435135 T m < (x.1 j).im) := by
  classical
  let w427780 : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (w435135 T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := w211692.F.w921727.w207411 (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => w427780 m x = P)) w886819
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, w427780 m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ w211692.GL.w683389 T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [w588651] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ w435135 T m := by simpa [w427780] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (w722223 η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [w427780] using hP

def v379283 {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : v623521 K 0) (w765278 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, v734540 κ (v734540 μ z) + v734540 κ' (v734540 μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in w947202, ∃ c0, ∀ x ∈ S m, ‖v734540 μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in w947202, ∃ c0, ∀ x ∈ S m, ‖B m (v734540 μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in w947202, ∀ d ζ E, v667774 (w765278 m) d ζ → v667774 (w765278 m) d (ζ + v734540 κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in w947202, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem w765612 (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (w414016 : w211692.GL.w355979 T)
    (w886819 : w524132 T S) (hMax : w211692.GL.w486910 T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (w765278 : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (w381662 : ℕ)
    (w846735 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (w745872 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (w914978 : ∀ m l, (w765278 m l).totalDegree ≤ w381662)
    (w428503 : ∀ m d ζ, M.w287700 m d ζ ↔ w273579 F (a m) ζ ∧ v667774 (w765278 m) d ζ)
    (hS : w662836 S (fun m x => x.1 ∈ 𝔉 ∧ M.w287700 m (w519884 (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (w966771 : v379283 T S w765278 Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (w795580 : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (w022361 : ∀ e, w662836 S (fun m x => MvPolynomial.eval (w519884 (g m x)) (Pm e m) = 0)) :
    ∃ (S' : v623521 M.K 0) (w196953 : v514832 M), w538744 S' S ∧ w524132 T S' ∧
      D.w766615 w196953 T S' g (w211692.GL.Loc T S) Pm ∧
      (Q → w196953.w342662 = w196953.ℓ → ∃ C : ℝ, ∀ᶠ m in w947202, ∀ x x' : X w196953.w417231 w196953.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖w196953.h m x - w196953.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', w721173, hli, w217862, w826362, w528198, hcomp, w366788⟩ :=
    w211692.GL.w346867.w543767 M.K (w211692.GL.Loc T S)
  have w857782 : ∀ m, 1 ≤ T m := w414016.2
  have w421401 : Tendsto T w947202 atTop := w414016.1
  have hμ : ∀ i, μ i ∈ w211692.GL.Loc T S := fun i => w217862 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w554030 : ∀ z, v734540 κ (v734540 μ z) + v734540 κ' (v734540 μ' z) = z := fun z =>
    funext fun j => w243758 μ μ' κ κ' w826362 z j
  have hinj : ∀ u E u' E', v734540 κ u + v734540 κ' E = v734540 κ u' + v734540 κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @w366788 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [w876608] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have w637352 : ∀ u E, v734540 μ' (v734540 κ u + v734540 κ' E) = E := fun u E => (hinj _ _ _ _ (w554030 _)).2
  have w795422 : w662836 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    w251443 hS fun m x h j => (w846735 _ h.1 j).2
  obtain ⟨r, B, ρ, hr, w287275, hinv, hQ⟩ := w966771 s' ℓ μ μ' κ κ' w554030 (by
    choose C hC using fun i => w258419 w857782 w795422 (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have w404670 : 0 ≤ T m := by linarith [w857782 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) w404670)
  obtain ⟨S1, hs1, hb1, w859586⟩ := w916490 w414016 w886819 hMax (w251443 hS fun m x h j => (w846735 _ h.1 j).1)
  let cd : w688233 M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (w745872 ζ), w765278, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', w255330, w529567, w018422, hx0, hcb⟩ := w211692.GL.w346867.w086550
    w211692.F.w921727.w207411 w211692.F.w921727.w872669 (X M.K 0) T w414016 S1 cd.w417231
    (fun q => cd.w353116 (cd.w986635.symm q)) (by
      intro q η hη
      have w022006 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (w857782 m) hη.le
      generalize cd.w986635.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have w337249 : 0 < T m := by linarith [w857782 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos w337249]
        exact ((div_le_one w337249).2 hb).trans (w022006 m)
      · obtain ⟨C, hC⟩ := w258419 w857782 w795422 (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, w287275.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (v734540 μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (w022006 m))
    hb1
  have hsub : w538744 S' S := fun m => (w255330 m).trans (hs1 m)
  have hS' := w758804 hS hsub
  have w580157 : ∀ {m : ℕ} {y : X cd.w417231 cd.ℓ}, y ∈ (cd.w196953 x0).w715144 S' m ↔ ∃ x ∈ S' m, cd.v602423 x0 m x = y :=
    fun {m y} => w211692.w026710.w371656.w477321 (w196953 := cd.w196953 x0)
  have w879395 : ∀ {P : ℕ → X cd.w417231 cd.ℓ → Prop}, w662836 S' (fun m x => P m (cd.v602423 x0 m x)) →
      w662836 ((cd.w196953 x0).w715144 S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := w580157.1 hy
    exact hm x hx
  have hbase : Base T ((cd.w196953 x0).w715144 S') := by
    refine ⟨η', w018422, w879395 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [w857782 m]) _)).2
      fun q => hm q x hx
  have w828021 : ∀ᶠ m in w947202, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have w020604 : ∀ G, w670009 T ((cd.w196953 x0).w715144 S') (cd.w605166 x0 G) := by
    rintro (e | k | l)
    · exact w486158 w709534 w647006 w830794 w409155 w421401 _ (cd.w334496 x0 w421401 _) (Pm e) δ
        (w795580 e)
    · refine w975280 w709534 w830794 w409155 w421401 Finset.univ
        (fun i m y => a m k i * F i (w745872 (cd.zeta x0 m y)))
        fun i _ => w161760 w830794 w421401 (fun m => a m k i) ?_
      refine cd.w837056 x0 w414016 w554030 _ hbase 𝔉 (fun ζ h j => (w846735 ζ h j).1) w828021
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ w211692.GL.Loc T S)
        (fun j hj => (w528198 j).1 (not_not.1 hj)) (fun j hj => ⟨?_, w879395 ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, w859586 j hj] with m h1 h2 using h2 _ (w255330 m h1)
      · filter_upwards [w859586 j hj] with m hm x hx
        rw [cd.w547990 x0 w554030]
        exact hm x (w255330 m hx)
    · exact cd.w256004 x0 w421401 _ w381662 w914978 l
  have w975828 : ∀ G, w662836 S' (fun m x => cd.w605166 x0 G m (cd.v602423 x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 w022361, hinv] with m h1 h2 h3 x hx
    have h4 := (w428503 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.w284914 x0 m _) _ = 0
      rw [cd.w688875 x0 w857782]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.w547990 x0 w554030]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.w284914 x0 m _) (cd.w014357 x0 m _)) (w765278 m l) = 0
      obtain ⟨E, e2⟩ := cd.w770439 x0 w554030 m x
      rw [cd.w688875 x0 w857782, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.w417231 cd.ℓ}, (∀ i, (cd.w196953 x0).f i m y = 0) →
      ∀ G, cd.w605166 x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [w688233.w196953] using this
  refine ⟨S', cd.w196953 x0, hsub, w529567, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.v602423 x0 m x = cd.v602423 x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.w547990 x0 w554030 m x, ← cd.w547990 x0 w554030 m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      w261823 := fun q => w020604 _
      w206765 := fun q => w879395 (w975828 _)
      w674636 := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.w605166 x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      w281465 := fun m x _ => cd.w688875 x0 w857782 m x
      w782393 := fun m x _ => cd.w547990 x0 w554030 m x
      w298176 := fun e e' h => Sum.inl_injective (cd.w986635.injective h)
      w254282 := fun m x e => rfl
      w232487 := cd.w255389 x0 w421401
      w689330 := fun m x => cd.v997628 x0 w637352 m x
      w888895 := by
        show ℓ + Module.finrank ℚ (w211692.GL.Loc T S) = M.K
        rw [← w217862, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      w826657 := fun w269957 hκ hm => hκ (hcomp w269957 hm)
      w834649 := hr
      w482009 := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := w580157.1 hy
        obtain ⟨x', -, rfl⟩ := w580157.1 hy'
        exact (cd.w041919 x0 m x).trans (cd.w041919 x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 w253539 hy0
        obtain ⟨x, -, rfl⟩ := w580157.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.w745081 m y = cd.v750528 x0 m := hh.trans (cd.w041919 x0 m x)
        refine (w428503 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show v667774 (w765278 m) (cd.w284914 x0 m y) (cd.zeta x0 m y)
        rw [cd.w509710 x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      w199536 := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.w199536 x0 w857782 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [w857782 m]) _)

end

end w810138.v028199.w387038
