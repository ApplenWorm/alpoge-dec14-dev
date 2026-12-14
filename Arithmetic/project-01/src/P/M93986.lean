import P.M21129

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ContDiff
open w341306 w341306.w776185
namespace w675311.w776185
namespace w502780
variable {n N k d : ℕ} {J : Type}
theorem v505063 {γ : ℂ → E N} {γ' : E N} (h : HasDerivAt γ γ' 0) (P : w704041 N) : HasDerivAt (fun τ => eval (γ τ) P) (∑ i, eval (γ 0) (pderiv i P) * γ' i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, eval_X]
    refine (a.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X, Pi.single_apply, apply_ite (eval (γ 0)), map_zero, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
theorem w942729 {P : w704041 N} (h : P.IsHomogeneous d) : P = ∑ α ∈ w276638 N d, C (P.coeff α) * monomial α 1 := by
  simp only [C_mul_monomial, mul_one]
  refine P.as_sum.trans (Finset.sum_subset (fun α m => ?_) fun α _ m => by rw [notMem_support_iff.1 m, map_zero])
  have : Finsupp.weight (fun _ => 1) α = d := h (mem_support_iff.1 m)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  simpa [w276638] using this
theorem v532100 (t v : E k) : HasDerivAt (fun τ : ℂ => t + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
theorem v231836 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E k → F} {t : E k} (h : DifferentiableAt ℂ f t) (v : E k) : HasDerivAt (fun τ : ℂ => f (t + τ • v)) (fderiv ℂ f t v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (v532100 t v) (by simp)
theorem w305471 {O : Set (E k)} (o : IsOpen O) {t : E k} (m : t ∈ O) (v : E k) : ∀ᶠ τ : ℂ in 𝓝 0, t + τ • v ∈ O := (v532100 t v).continuousAt.eventually_mem (o.mem_nhds (by simpa using m))
theorem w070490 [Fintype J] {a b : ℕ} {U : Set (E k)} {G : E k → J → w704041 N} (f : w675311.w505523 n d a b U G) {t : E k} (m : t ∈ U) {v : E k} {γ : E k → E N} {γ' : E N}
    (h : HasDerivAt (fun τ : ℂ => γ (t + τ • v)) γ' 0) (c : ∀ᶠ τ : ℂ in 𝓝 0, γ (t + τ • v) ∈ v439092 (G (t + τ • v))) (j : J) : w327731 (G t) (γ t) γ' j + eval (γ t) (w219778 d G t v j) = 0 := by
  have e := (HasDerivAt.fun_sum fun α (_ : α ∈ w276638 N d) => (v231836 (f.holo j α t m).differentiableAt v).fun_mul (v505063 h (monomial α 1))).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ((c.and (w305471 f.isOpen m v)).mono fun τ w => by
      have := w.1.2 j
      rw [w942729 (f.form _ w.2 j)] at this
      simpa only [map_sum, map_mul, eval_C] using this))
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at e
  rw [add_comm, ← e, w327731, w219778, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => by rw [eval_monomial, eval_monomial, one_mul]
  conv_lhs => rw [w942729 (f.form t m j)]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem v081207 {P : w704041 N} (h : P.IsHomogeneous d) (s : ℂ) (x : E N) : eval (s • x) P = s ^ d * eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m w => ?_
  simp only [eval_monomial, Pi.smul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring
theorem v833398 {G ξ : J → w704041 N} (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {s : ℂ} (s0 : s ≠ 0) {x Y Y' : E N} (e : ∀ j, w327731 G x Y j + eval x (ξ j) = 0)
    (e' : ∀ j, w327731 G (s • x) Y' j + eval (s • x) (ξ j) = 0) : w327731 G x (s⁻¹ • Y' - Y) = 0 := _root_.funext fun j => by
  rcases d with _ | d
  · rw [w327731, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 (h j))]
    simp
  replace e := e j
  replace e' := e' j
  simp only [w327731, v081207 (h j).pderiv, v081207 (h' j), Nat.add_sub_cancel, mul_assoc, ← Finset.mul_sum, pow_succ, ← mul_add, mul_eq_zero, pow_ne_zero d s0, false_or] at e e'
  simp only [w327731, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ s⁻¹, ← Finset.mul_sum, Pi.zero_apply]
  rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e', mul_neg, inv_mul_cancel_left₀ s0, sub_self]
theorem v460242 (L : E N →L[ℂ] E N) {p : E n → E N} {y : E n} (h : w566318 p y) (w : E n) : fderiv ℂ (fun y => L (p y)) y w = L (fderiv ℂ p y w) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv w
theorem w729444 {L : E N →L[ℂ] E N} (i : Function.Injective L) {p : E n → E N} {y : E n} (h : w566318 p y) : w566318 (fun y => L (p y)) y :=
  ⟨(L.analyticAt _).comp h.1, fun a w e => h.2 a w (i (by rw [map_add, map_smul, ← v460242 L h, map_zero]; exact e))⟩
theorem w932147 (fs : w313805) {p p' Y Y' : E n → E N} {y u : E n} {τ : E n → E n} {s : E n → ℂ} {a : ℂ} (h : w566318 p y) (h' : w566318 p' (τ y)) (w698502 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) (e' : Y' (τ y) = s y • (Y y + fderiv ℂ p y u) + a • p y) : w142141 p' Y' (τ y) = fderiv ℝ τ y (w142141 p Y y + u) := by
  obtain ⟨-, -, -, -, b, -, -, c⟩ := fs n N p (fun _ => Y y + fderiv ℂ p y u) y h
  rw [(c p' Y' τ s a h' w698502 as e).2 e', (b _).2 fun w => ?_]
  rw [map_add, add_sub_add_right_eq_sub]
  exact ((fs n N p Y y h).2.2.2.2.1 _).1 rfl w
section
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {c : w289150 n M} {x : M}
theorem w704470 {μ ν : M → E n →L[ℝ] E n} {V W : E n → E n} (a : v113175 ν c V x) (b : v113175 μ c W x) : v113175 (ν + μ) c (V + W) x := ⟨a.1, a.2.1, (a.2.2.and b.2.2).mono fun y h => by
  have e : ∀ A B : E n →L[ℝ] E n, v034485 (A + B) = v034485 A + v034485 B := fun A B => by
    simp only [v034485, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add]
    abel
  refine ⟨h.1.1.add h.2.1, ?_⟩
  rw [fderiv_add (h.1.1.differentiableAt (by simp)) (h.2.1.differentiableAt (by simp)), e, ← h.1.2, ← h.2.2, ← e]
  simp only [w225892, Pi.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]⟩
theorem w955998 {G ξ : J → w704041 N} {ε : M → w427199 N} {p Y : E n → E N} (h : Loc G ξ ε c p Y x) : ∀ᶠ x' in 𝓝 x, Loc G ξ ε c p Y x' := by
  filter_upwards [c.open_source.mem_nhds h.2.1.1, (c.continuousAt h.2.1.1).eventually (h.2.1.2.eventually_nhds.and (h.2.2.1.eventually_analyticAt.and h.2.2.2.eventually_nhds))] with x' m w
  exact ⟨h.1, ⟨m, w.1⟩, w.2⟩
end
theorem w672876 (fs : w313805) (pt : w736837) (co : v947285) {G ξ : J → w704041 N} (hG : ∀ j, (G j).IsHomogeneous d) {Z : w990568 n} {ε : Z.M → w427199 N} {μ} (v : w473805 (n := n) d G ξ ε μ)
    (ex : ∀ x, ∃ (c : w289150 n Z.M) (p Y : E n → E N), Loc G ξ ε c p Y x) {L : E N →L[ℂ] E N} (i : Function.Injective L) (L' : E N →L[ℂ] E N) : ∃ μ₀, w148085 (μ₀ - μ) ∧
      ∀ (c : w289150 n Z.M) p Y x, Loc G ξ ε c p Y x → v113175 μ₀ c (-w142141 (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := by
  have w412269 : ∀ (c c' : w289150 n Z.M) p Y p' Y' x, Loc G ξ ε c p Y x → Loc G ξ ε c' p' Y' x → (-w142141 (fun y => L (p' y)) (fun y => L' (p' y) + L (Y' y)) - -w142141 p' Y') (c' x) =
      v159054 c c' (c x) ((-w142141 (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -w142141 p Y) (c x)) := fun c c' p Y p' Y' x h h' => by
    obtain ⟨-, w698502, s, as, e⟩ := (pt n N d J _ G ε c c' p p' x).2 ((pt n N d J _ G ε c c p p x).1 h.2.1).1 ((pt n N d J _ G ε c' c p' p x).1 h'.2.1).1
    have q : c' x = (c' ∘ c.symm) (c x) := congrArg c' (c.left_inv h.2.1.1).symm
    have m := h.2.1.2.self_of_nhds
    have m' := h'.2.1.2.self_of_nhds.1
    have z := h'.2.2.2.self_of_nhds
    have e0 : s (c x) ≠ 0 ∧ p' ((c' ∘ c.symm) (c x)) = s (c x) • p (c x) := e.self_of_nhds
    rw [q] at m' z ⊢
    rw [e0.2] at z
    obtain ⟨a, u, w⟩ := (m.2.2.2 _).1 (v833398 hG v.1 e0.1 h.2.2.2.self_of_nhds z)
    rw [sub_eq_iff_eq_add, inv_smul_eq_iff₀ e0.1] at w
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [w932147 fs (Y := Y) (u := u) (a := s (c x) * a) m.1 m' w698502 as (e.mono fun _ h => h.2) (by rw [w]; module),
      w932147 fs (Y := fun y => L' (p y) + L (Y y)) (u := u) (a := s (c x) * a) (w729444 i m.1) (w729444 i m') w698502 as (e.mono fun _ h => (congrArg L h.2).trans (map_smul _ _ _)) (by
        simp only [w, e0.2, v460242 L m.1, map_smul, map_add]
        module)]
    simp only [v159054, map_add, map_sub, map_neg]
    abel
  obtain ⟨a, b⟩ := co n Z (fun c V x => ∃ p Y, Loc G ξ ε c p Y x ∧ V = -w142141 (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -w142141 p Y) (by
    rintro c _ x ⟨p, Y, h, rfl⟩
    refine ⟨h.1, h.2.1.1, ?_⟩
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually (w955998 h), h.2.1.2, h.2.2.1.eventually_analyticAt] with y w m a
    exact ⟨((fs n N _ _ y (w729444 i m.1)).2.2.2.2.2.1 ((((L'.analyticAt _).comp m.1.1).add ((L.analyticAt _).comp a)).contDiffAt.restrict_scalars ℝ)).neg.sub
      ((fs n N p Y y m.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, p, Y, w, rfl⟩)
  obtain ⟨ν, hν⟩ := a (by
    rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    refine (Eventually.eventually_nhds ?_).mono fun y w => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq w
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually ((w955998 h).and (w955998 h')), c.eventually_right_inverse' h.2.1.1] with y w e
    rw [w412269 c c' p Y p' Y' _ w.1 w.2, e, sub_self])
  have l : ∀ (c : w289150 n Z.M) p Y x, Loc G ξ ε c p Y x → v113175 (ν + μ) c (-w142141 (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := fun c p Y x h => by
    simpa only [sub_add_cancel] using w704470 (hν c _ x ⟨p, Y, h, rfl⟩) (v.2.2 c p Y x h)
  refine ⟨ν + μ, b ?_ _ _ fun x => ?_, l⟩
  · rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    exact w412269 c c' p Y p' Y' x h h'
  obtain ⟨c, p, Y, h⟩ := ex x
  exact ⟨c, _, _, l c p Y x h, v.2.2 c p Y x h, p, Y, h, rfl⟩
end w502780
open w502780 in
theorem w755806 : w313805 → w736837 → w170231 → w960306 → v947285 → w605949 → w068248 → w731581 := by
  intro fs pt ge gc co _ li n N k d a b J _ U G Z ε w002935 pr G' g t v Z' ε' μ μ' w650965 w412269 hg w410407 w634831 w573381 hv'
  obtain ⟨Φ, w956954, sc, hΦ⟩ := li n N d J _ _ Z' (Z t) ε' (ε t) (g t) w634831 (pr t w410407) (hg t w410407).1 (hg t w410407).2
  let L : w427199 N → E N →L[ℂ] E N := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
  let g' : w427199 N := Matrix.of fun i j => fderiv ℂ (fun y => g y i j) t v
  have ex : ∀ x, ∃ (c : w289150 n (Z t).M) (p Y : E n → E N), Loc (G' t) (w219778 d G' t v) ε' (v037707 Φ c) p Y x ∧
      Loc (G t) (w219778 d G t v) (ε t) c (fun y => L (g t) (p y)) (fun y => L g' (p y) + L (g t) (Y y)) (Φ x) := fun x => by
    obtain ⟨z, m, e⟩ := w634831.lines.2.le ⟨x, rfl⟩
    obtain ⟨Ω, D, O, l, Λ, P, w779923, w934220, w269608, w182991, l1⟩ := ge n N k d a b J U G' w650965 t w410407 z m
    obtain ⟨w595411, w495851⟩ := w779923.w069986 t w269608 z ⟨m, w934220⟩ l1
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G' Ω D O l Λ P w779923 ⟨_, w595411⟩
    obtain ⟨c, rfl, -, h⟩ := h t w269608 w634831.form _ ε' w634831.lines
    have xs : x ∈ c.source := by
      have := (h _ (c.map_target w595411)).2.1
      rw [c.right_inv w595411, w495851, e] at this
      exact w634831.lines.1.injective this ▸ c.map_target w595411
    obtain ⟨c, rfl⟩ : ∃ c', v037707 Φ c' = c := ⟨v037707 Φ.symm c, OpenPartialHomeomorph.ext _ _ (fun x => by simp [v037707]) (fun x => by simp [v037707]) (by ext; simp [v037707])⟩
    have hc := (w634831.w499379 _).2 fun x m => ⟨_, (h x m).2.2⟩
    have nb := w779923.w187987.2.1.mem_nhds ((v037707 Φ c).map_source xs)
    have w656684 := w779923.w464246 (_, t) ⟨(v037707 Φ c).map_source xs, w269608⟩
    have w959806 : AnalyticAt ℂ (fun y => fderiv ℂ P (y, t) (0, v)) (v037707 Φ c x) :=
      ((ContinuousLinearMap.apply ℂ (E N) ((0 : E n), v)).analyticAt _).comp (w656684.fderiv.comp₂ analyticAt_id analyticAt_const)
    have w237790 : ∀ y ∈ (v037707 Φ c).target, HasDerivAt (fun τ : ℂ => P (y, t + τ • v)) (fderiv ℂ P (y, t) (0, v)) 0 := fun y w =>
      (w779923.w464246 (y, t) ⟨w, w269608⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ y).prodMk (v532100 t v)) (by simp)
    refine ⟨c, fun y => P (y, t), _, ⟨hc, (h x xs).2.2, w959806, mem_of_superset nb fun y w => w070490 w650965 w410407 (γ := fun t => P (y, t)) (w237790 y w)
      ((w305471 w779923.w187987.2.2 w269608 v).mono fun τ o => (w779923.mem y w _ o).1.1)⟩, (hΦ c).1.2 hc, ((hΦ c).2 _ x).1 (h x xs).2.2,
      (((L g').analyticAt _).comp (w656684.comp₂ analyticAt_id analyticAt_const)).add (((L (g t)).analyticAt _).comp w959806), mem_of_superset nb fun y w =>
        w070490 w002935 w410407 (γ := fun t => g t *ᵥ P (y, t)) (hasDerivAt_pi.2 fun i => ?_) ((w305471 w779923.w187987.2.2 w269608 v).mono fun τ o => ((hg _ (w182991 o)).2 _).1 (w779923.mem y w _ o).1.1)⟩
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (v231836 (w412269 i j t w410407).differentiableAt v).fun_mul (hasDerivAt_pi.1 (w237790 y w) j)).congr_deriv ?_
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
    rfl
  obtain ⟨μ₀, w246440, l⟩ := w672876 fs pt co w634831.form hv' (fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨_, p, Y, h.1⟩) (L := L (g t))
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hg t w410407).1))) (L g')
  exact ⟨Φ, μ₀, w956954, sc, fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨c, _, w573381.2.2 c _ _ _ h.2, l _ p Y x h.1⟩, w246440⟩
end w675311.w776185
