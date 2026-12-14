import P.M19077

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w399838.v999912.w732326
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := w229600 (3 / 4) a
def v276258 (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def w665140 (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def w277285 (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := w422446 N p (v276258 e z j) (z j)
theorem w764601 (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem w305471 (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem w362568 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (v276258 e z j) ξ :=
  (o _ (w764601 h j x)).comp (w923700 z j ξ)
theorem w552103 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (v276258 e z j) (v276258 (w665140 j e) z j ξ) ξ :=
  (o _ (w764601 h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem w384554 (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (w665140 j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem w536648 (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((w665140 j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (v276258 e z j) (z j) = (w665140 j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [v276258]⟩
  | succ i h =>
    refine ⟨(h (w384554 o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (w384554 o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((w305471 (c j)).mono fun η x => (w552103 o c j x).deriv)
theorem w935701 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : w277285 N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (w665140 j)^[i] e z := by
  unfold w277285 w422446; exact sum_congr rfl fun i _ => by rw [(w536648 i o).2 z h]
theorem w413306 (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (w277285 N p j e) (U a) :=
  AnalyticOnNhd.congr w113056 (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((w536648 i o).1 z h)) fun z h => (w935701 o h).symm
theorem w573019 (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : w422446 N p g ξ = ∑ t ∈ s, c t * w422446 N p (h t) ξ := by
  simp only [w422446, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem w137071 {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : w422446 N p (g - h) ξ = w422446 N p g ξ - w422446 N p h ξ := by
  simp only [w422446, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem w468673 : v276258 (w277285 N p j e) z j = w422446 N p (v276258 e z j) := funext fun ξ => by
  unfold v276258 w277285 v276258; simp only [update_idem, update_self]
theorem w931671 (c : l ≠ j) : w277285 N p l e (update z j ξ) = w422446 N p (v276258 e (update z j ξ) l) (z l) := by rw [w277285, update_of_ne c]

theorem w347421 (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def w806956 (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem w053033 (h : z ∈ w806956 S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem w434232 {S' : Finset (Fin a)} (h : z ∈ w806956 S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ w806956 S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem w761954 (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure v601406 (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  w464246 : AnalyticOnNhd ℂ e (U a)
  w301269 : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (v276258 e z j) ξ = 0
  w236842 : ∀ z ∈ w806956 S, ‖e z‖ ≤ C * wt K S z
  w994276 : ∀ j ∈ S, ∀ z ∈ w806956 S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem v601406.congr (h : v601406 K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : v601406 K S C e' where
  w464246 := h.w464246.congr w113056 u
  w301269 j x z c ξ y := by
    rw [← h.w301269 j x z c ξ y, w347421, w347421]
    exact sum_congr rfl fun k _ => by rw [v276258, v276258, u _ (w764601 c j (by simpa using y))]
  w236842 z c := u z (w053033 c) ▸ h.w236842 z c
  w994276 j x z c ξ y w := by rw [← u z (w053033 c), ← u _ (w764601 (w053033 c) j ((w053033 c j).trans_le y))]; exact h.w994276 j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖w422446 N p g z‖ ≤ κ * B ∧ ‖deriv (w422446 N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem w341115 (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem v601406.v791119 (o : One K N p κ) (h : v601406 K S C e) (c : l ∉ S) : v601406 K (insert l S) (κ * C) (w277285 N p l e) := by
  have key : ∀ z ∈ w806956 (insert l S), _ := fun z x => o (v276258 e z l) (C * wt K (insert l S) z) (fun _ y => w362568 h.w464246 (w053033 x) l (w341115 y))
    (fun _ y => h.w301269 l c z (w053033 x) _ (w341115 y)) fun ξ y w => by
      rw [mul_assoc, ← w761954 c]; exact h.w236842 _ (w434232 x (subset_insert _ _) y w fun t => (c t).elim)
  have w121566 : ∀ z ∈ w806956 (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨w413306 h.w464246, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (w121566 z x).1 (w121566 z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [w347421]
    simp only [v276258, w931671 n]
    rw [← w573019 (g := fun _ => 0) univ _ (fun k _ => w362568 h.w464246 (w764601 u j (by simpa using y)) l (u l)) ((w305471 (u l)).mono fun η t => by
      rw [← h.w301269 j (fun t => x (mem_insert_of_mem t)) _ (w764601 u l t) ξ y, w347421]
      exact sum_congr rfl fun k _ => by rw [v276258, v276258, update_comm n])]
    simpa using w573019 (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := v276258 (w277285 N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (w362568 (w413306 h.w464246) (w053033 u) l ((w053033 u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨w456038, w475049⟩ := key z u η ((w121566 z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [w468673]
        exact w475049.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans w456038)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (w121566 z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [v276258, update_eq_self, mul_assoc] using this
  have w541482 : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := w764601 (w053033 u) j ((w053033 u j).trans_le y)
  rw [w931671 n, w277285, ← w137071 (w362568 h.w464246 v l (w053033 u l)) (w362568 h.w464246 (w053033 u) l (w053033 u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (w362568 h.w464246 v l (w341115 t)).sub (w362568 h.w464246 (w053033 u) l (w341115 t)))
    (fun η t => ?_) (fun η t r => ?_) _ (w121566 z u).1 (w121566 z u).2).1.trans_eq (by ring)
  · have a1 := h.w301269 l c _ v η (w341115 t)
    have a2 := h.w301269 l c _ (w053033 u) η (w341115 t)
    rw [w347421] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.w994276 j w541482 _ (w434232 u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), w761954 c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem v601406.fin (h : v601406 K univ C e) (x : z ∈ w720778 a) : ‖e z‖ ≤ C ∧ ∀ j, ‖w665140 j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ w806956 univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.w236842 z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => v276258 e z j (z j + ξ)) (w665140 j e z) ((0 : ℝ) : ℂ) := by
    have := w552103 h.w464246 (w053033 u) j (w053033 u j)
    rw [v276258, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [v276258, w] using h.w994276 j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → w290106 n q} {v : Fin n → V a → ℂ}
def v893965 (f : V a → V m) (G : V a → w290106 n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, v921748 d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (w408590 : w417231 R (U a) f) (w419095 : w911996 R f G)
include g w408590
theorem v893965.w464246 (h : v893965 f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr w113056 (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).w464246 w113056 w408590.1 z c)) fun z c => (h.2 i z c).symm
include w419095
theorem v893965.w732350 (h : v893965 f G d v) : v893965 f G (d + R) fun i => w665140 j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := w419095 j
  refine ⟨_, fun t => (v921748.v078602 univ fun k _ => (s k).mul (o t k)).add ((s t).w107538 w113056 w408590 j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (w113056.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).w464246 w113056 w408590.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem v893965.w177911 (h : v893965 f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (w481483 : v921748 R (U a) f (· j)) : v893965 f G (d + (N + 3) * R) fun i => w277285 N p j (v i) := by
  have : ∀ k, v893965 f G (d + k * R) fun i => (w665140 j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.w732350 g w408590 w419095 (j := j)
  choose A s u using this
  refine ⟨_, fun t => v921748.v078602 (range N) fun k x => ((w481483.v185148 (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [w935701 (h.w464246 g w408590 i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem v044035 (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (w613781 : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, w422446 N p u.eval ξ = u.eval 0)
    (w481483 : ∀ j, v921748 R (U a) f (· j)) (h : v893965 f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ v276258 (θ i) z j = u.eval)
    (b : ∀ i, v601406 K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, v893965 f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, v601406 K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.w177911 g w408590 w419095 dp (w481483 l), fun i => ((b i).v791119 o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, w780697⟩ := t i (S.piecewise 0 z) l
    have : v276258 (fun z => v i z - θ i (S.piecewise 0 z)) z l = v276258 (v i) z l - u.eval := funext fun ξ => by
      rw [← w780697]; simp only [v276258, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [w277285, this, w137071 (h := u.eval) (w362568 (h.w464246 g w408590 i) x l (x l)) (analyticAt_id.aeval_polynomial u), w613781 u u1, piecewise_insert, ← congrFun w780697 0]
    rfl

end w399838.v999912.w732326
