import P.M44587
import P.M02708

namespace w242173.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem w347127 (h : w421579 Ω) {k : ℝ} {F : V n → ℂ} (hF : w750543 Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨f, hf, e⟩ := hF
  have w085608 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (w637329 hf w085608).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, w384041, hP]

theorem w313111 (h : w421579 Ω) (a : V n) : IsOpen {x | w385834 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.w499379.v887515.comp (by fun_prop)) continuous_const

theorem w397068 (h : w421579 Ω) (a : V n) : Dense {x | w385834 Ω (a + x) ≠ 0} :=
  (w347127 h h.w499379 h.w202960).preimage (Homeomorph.addLeft a).isOpenMap

theorem w421579.w937067 (h : w421579 Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : v821038 m Ω a ≠ 0 := by
  intro w573381
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, w780697⟩ := ((w397068 h y).inter_of_isOpen_left (w397068 h (-y))
    (w313111 h y)).nonempty
  obtain ⟨e, he⟩ := w535682 h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [w573381, ← hy] at this
  have w991243 : w385834 Ω (y + -u) ≠ 0 := by
    rw [← w932225, show -(y + -u) = -y + u by abel]
    exact w780697
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) w991243) w991243 this.symm

omit [Fintype n] in
theorem w047407 (i : n) : w502884 (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [w502884]
    · simp [w502884, e]
  · simp [w502884]

omit [Fintype n] in
theorem w547102 (i : n) : w502884 (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [w502884]
  · by_cases e : j = i
    · subst e; simp [w502884]
    · simp [w502884, e]

theorem w157043 {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (w502884 l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [w047407] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [w547102] using hN (0, Pi.single i 1)

theorem w490879 (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem w431108 {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem w296844 (h : w421579 Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    v159054 1 a (w385834 Ω) (w + w502884 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (w502884 l) w : ℝ)) *
      ex ((2 * sym a (w502884 l) : ℝ) : ℂ) * v159054 1 a (w385834 Ω) w := by
  simp only [v159054, add_right_comm w (w502884 l), w458608 h]
  have e : ex ((1 : ℝ) * sym a (w + w502884 l)) * ex (-(sym (w502884 l) (w + a) : ℝ)) =
      ex (-(sym (w502884 l) w : ℝ)) * ex ((2 * sym a (w502884 l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← w350773, ← w350773, ← w350773]
    congr 1
    rw [w417129, w417129, w821491 (w502884 l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * w385834 Ω (w + a)) * e

omit [DecidableEq n] in
theorem w302577 (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    v159054 1 a (w385834 Ω) x * v159054 1 a (w385834 Ω) y * v159054 1 a (w385834 Ω) z * v159054 1 a (w385834 Ω) w =
      w385834 Ω (a + x) * w385834 Ω (a + y) * w385834 Ω (a + z) * w385834 Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← w350773, ← w350773, ← w350773, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← w417129, ← w417129, ← w417129, hs, w313575]
    simp [w156590]
  simp only [v159054, add_comm _ a]
  linear_combination (w385834 Ω (a + x) * w385834 Ω (a + y) * w385834 Ω (a + z) * w385834 Ω (a + w)) * e

theorem w421579.v803332 (h : w421579 Ω) {a a' : V n} {c : ℂ} (k : v821038 2 Ω a = c • v821038 2 Ω a') :
    ∃ l, a = a' + w502884 l := by
  classical
  obtain ⟨P, hP⟩ := h.w867373
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.w937067 even_two two_ne_zero a (by simpa using k)
  set F := v159054 1 a (w385834 Ω) with hF
  set G := v159054 1 a' (w385834 Ω) with hG
  set S : Set (V n) := {x | w385834 Ω (a + x) ≠ 0} ∩ {x | w385834 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (w313111 h a).inter (w313111 h a')
  have hd : Dense S := (w397068 h a).inter_of_isOpen_left (w397068 h a')
    (w313111 h a)
  have w042989 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (w384041 _) (by rw [add_comm]; exact hx.1)
  have w400965 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (w384041 _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (w042989 x hx) (w400965 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := w844847 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := w535682 h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← w302577 _ hs] at e1 e2
    have w694113 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := w400965 x hx
    have := w400965 y hy
    have := w400965 z hz
    have := w400965 w hw
    field_simp
    linear_combination w694113)
  let X : V n → ℂ := fun x => χ x
  have w214124 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have w689064 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have w581521 : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have w778853 : X 0 = 1 := by
    have := w689064 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (w214124 0)
  obtain ⟨f, hf, w160708⟩ := h.w499379.v159054 h a
  obtain ⟨g, hg, eg⟩ := h.w499379.v159054 h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have w586492 : g (P w) ≠ 0 := by
      have := w400965 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv w586492)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [w581521 _ hz, hF, hG, w160708, eg, mul_div_mul_left _ _ (w384041 _), ← hP, P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← w689064, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have w673928 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have w117843 : ∀ l, X (w502884 l) = ex ((2 * sym (a - a') (w502884 l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, w780697⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (w502884 l)).isOpenMap) ho).nonempty
    have e1 := w581521 _ w780697
    simp only [Homeomorph.coe_addRight] at e1
    rw [w689064, w581521 _ u1, hF, hG, w296844 h, w296844 h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (w502884 l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (w502884 l) : ℝ) : ℂ) * ex ((2 * sym a' (w502884 l) : ℝ) : ℂ) := by
      rw [← w350773, ← ofReal_add, ← mul_add, ← w102953, sub_add_cancel]
    rw [e2] at e1
    have := w042989 u u1
    have := w400965 u u1
    have := C.ne_zero
    have := w384041 (-(sym (w502884 l) u : ℝ))
    have := w384041 ((2 * sym a' (w502884 l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [w689064, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (w214124 x)) (norm_ne_zero_iff.2 (w214124 y))]
  have w102596 : Continuous N := w673928.norm.log fun x => norm_ne_zero_iff.2 (w214124 x)
  have w314287 := w157043 (N := (N.toRealLinearMap w102596 : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (w502884 l)‖ = 0
    rw [w117843, w490879, Real.log_one]
  have w250094 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun w314287 x
    rw [← Real.exp_log (norm_pos_iff.2 (w214124 x)), this, Real.exp_zero]
  have w198598 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [w250094])) (P x) (P 0)
    simpa [w778853] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (w502884 l) = k := fun l => w431108 (by rw [← w117843, w198598])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [w547102] at this
    simp [sym] at this
    simp only [w502884, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [w047407] at this
    simp [sym] at this
    simp only [w502884, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem w903999 (a b : n → ℝ) : w040329 (a + b) = w040329 a + w040329 b := by
  funext i; simp [w040329]

theorem w476744 (h : w421579 Ω) : AnalyticOnNhd ℂ (v384309 Ω) Set.univ :=
  w453199 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem w619307 (h : w421579 Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : w529675 n 2 → ℂ, ∀ z, ∑ i, e i * w619250 2 Ω z i =
      v384309 Ω (z + a) * v384309 Ω (z + b) * v384309 Ω (z + c) * v384309 Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := w535682 h even_two two_ne_zero hs'
  set K := ex (w040329 a.1 ⬝ᵥ P a + w040329 b.1 ⬝ᵥ P b + w040329 c.1 ⬝ᵥ P c + w040329 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := w384041 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.w176660, w385834, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    w903999] at e1
  have e2 : ex ((w040329 x.1 + w040329 a.1) ⬝ᵥ (P x + P a)) * ex ((w040329 x.1 + w040329 b.1) ⬝ᵥ (P x + P b)) *
      ex ((w040329 x.1 + w040329 c.1) ⬝ᵥ (P x + P c)) * ex ((w040329 x.1 + w040329 d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (w040329 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← w350773, ← w350773, ← w350773, ← w350773]
    congr 1
    have s1 : w040329 x.1 ⬝ᵥ P a + w040329 x.1 ⬝ᵥ P b + w040329 x.1 ⬝ᵥ P c + w040329 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : w040329 a.1 ⬝ᵥ P x + w040329 b.1 ⬝ᵥ P x + w040329 c.1 ⬝ᵥ P x + w040329 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← w903999, ← w903999,
        ← w903999, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [w040329, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have w465394 := w384041 (2 ^ 2 * (w040329 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero w465394 K0)
  have w694113 : ex (2 ^ 2 * (w040329 x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * w619250 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (w040329 x.1 ⬝ᵥ P x)) * w619250 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [w694113, e1, ← e2]
  ring

theorem w772371 (h : w421579 Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    v384309 Ω (z + w443008 Ω (w502884 l)) = κ * ex (-2 * (w040329 (w502884 l).1 ⬝ᵥ z)) * v384309 Ω z := by
  obtain ⟨P, hP⟩ := h.w867373
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(w040329 (w502884 l).1 ⬝ᵥ P (w502884 l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (w384041 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := w458608 h l x
  generalize w502884 l = y at e1 ⊢
  simp only [w385834, ← hP, map_add, Prod.fst_add, w903999] at e1
  have s : w040329 x.1 ⬝ᵥ P y = w040329 y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : w040329 x.1 ⬝ᵥ Ω *ᵥ w040329 y.1 = w040329 y.1 ⬝ᵥ Ω *ᵥ w040329 x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, w040329 u ⬝ᵥ w040329 v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [w040329, dotProduct]
    simp only [hP, w443008, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((w040329 x.1 + w040329 y.1) ⬝ᵥ (P x + P y)) * ex (-(w040329 y.1 ⬝ᵥ P y)) *
      ex (-2 * (w040329 y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (w040329 x.1 ⬝ᵥ P x) := by
    rw [← w350773, ← w350773, ← w350773]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (w384041 ((w040329 x.1 + w040329 y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * v384309 Ω (P x)) * e2

omit [DecidableEq n] in
theorem w937230 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem w421579.w768222 (h : w421579 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (w619250 2 Ω) z t = c • w619250 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.w867373
  have w464246 := w476744 h
  have w950310 : Differentiable ℂ (v384309 Ω) := differentiableOn_univ.1 w464246.differentiableOn
  have w269440 : Differentiable ℂ (w619250 2 Ω) := differentiableOn_univ.1
    (w706034 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (v384309 Ω) w t
  have w577489 : Differentiable ℂ D :=
    (differentiableOn_univ.1 w464246.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have w010263 : v384309 Ω ≠ 0 := fun e => h.w202960 (funext fun a => by simp [w385834, e])
  have hd := w637329 w950310 w010263
  have ho : IsOpen {w | v384309 Ω w ≠ 0} := isOpen_ne_fun w950310.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := w844847 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / v384309 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := w619307 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((w937230 w950310 z (x - z) t).fun_mul (w937230 w950310 z (y - z) t)).fun_mul
      (w937230 w950310 z (u - z) t)).fun_mul (w937230 w950310 z (w - z) t)
    have w079641 := w937230 w269440 z 0 t
    simp only [add_zero, k] at w079641
    have w166225 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 w079641 i).const_mul (e i)
    simp only [he] at w166225
    have w285968 := l1.unique w166225
    have w924829 : ∑ i, e i * (c • w619250 2 Ω z) i = c * ∑ i, e i * w619250 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [w924829, he] at w285968
    simp only [zero_smul, add_zero, add_sub_cancel] at w285968
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : v384309 Ω x ≠ 0 := hx
    have hy' : v384309 Ω y ≠ 0 := hy
    have hu' : v384309 Ω u ≠ 0 := hu
    have hw' : v384309 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination w285968)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have w645653 : ∀ w, v384309 Ω w ≠ 0 → N w = D w / v384309 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (v384309 Ω w)⁻¹ - C.toAdd) w :=
      ((w577489 _).mul ((w950310 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [w645653 x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have w098477 : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have w685173 : ∀ l, N (w443008 Ω (w502884 l)) = Real.pi * I * (-2 * (w040329 (w502884 l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, w269957, hκ⟩ := w772371 h l
    have l1 := w937230 w950310 w (w443008 Ω (w502884 l)) t
    have w079641 := w937230 w950310 w 0 t
    simp only [add_zero] at w079641
    have w166225 : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (w040329 (w502884 l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (w040329 (w502884 l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (w040329 (w502884 l).1 ⬝ᵥ t)).const_add
        (w040329 (w502884 l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have w285968 := (w166225.cexp.const_mul κ).fun_mul w079641
    simp only [hκ, ex] at l1
    have w924829 := l1.unique w285968
    simp only [zero_smul, add_zero] at w924829
    have hw' : v384309 Ω w ≠ 0 := hw
    have w503105 : v384309 Ω (w + w443008 Ω (w502884 l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero w269957 (w384041 _)) hw'
    have e1 := w645653 _ w503105
    rw [map_add, w645653 _ hw', hκ] at e1
    simp only [D, w924829, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (w040329 (w502884 l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (w040329 (w502884 l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have w763331 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := w685173 (0, Pi.single i 1)
    have e : w443008 Ω (w502884 (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [w547102]
      funext j
      by_cases e : j = i
      · subst e; simp [w443008, w040329, mulVec, dotProduct]
      · simp [w443008, w040329, mulVec, dotProduct, e]
    rw [e, w098477, w547102] at this
    simpa [w040329, dotProduct] using this
  funext i
  have := w685173 (Pi.single i 1, 0)
  rw [w098477, w763331, w047407] at this
  have e : w040329 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : w040329 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [w040329]
      · simp [w040329, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end w242173.K
