import Mathlib.Analysis.Calculus.LineDeriv.Basic
import P.M03460

namespace w403962.w732699

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem w203816 (h : w021954 Ω) {k : ℝ} {F : w340506 n →
    ℂ} (hF : w547856 Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨f, hf, e⟩ := hF
  have w085608 : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (w681862 hf w085608).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, w660276, hP]

theorem w959068 (h : w021954 Ω) (a : w340506 n) :
    IsOpen {x | w498431 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.w515119.v887515.comp (by fun_prop)) continuous_const

theorem w658255 (h : w021954 Ω) (a : w340506 n) :
    Dense {x | w498431 Ω (a + x) ≠ 0} :=
  (w203816 h h.w515119
    h.w071314).preimage (Homeomorph.addLeft a).isOpenMap

theorem w021954.w023966 (h : w021954 Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : w340506 n) : w456002 m Ω a ≠ 0 := by
  intro w573381
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, w780697⟩ :=
    ((w658255 h y).inter_of_isOpen_left (w658255 h (-y))
    (w959068 h y)).nonempty
  obtain ⟨e, he⟩ := w378932 h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [w573381, ← hy] at this
  have w991243 : w498431 Ω (y + -u) ≠ 0 := by
    rw [← w109532, show -(y + -u) = -y + u by abel]
    exact w780697
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) w991243) w991243 this.symm

omit [Fintype n] in
theorem w180692 (i : n) :
    w099752 (Pi.single i 1, 0) = ((Pi.single i 1, 0) : w340506 n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [w099752]
    · simp [w099752, e]
  · simp [w099752]

omit [Fintype n] in
theorem w544532 (i : n) :
    w099752 (0, Pi.single i 1) = ((0, Pi.single i 1) : w340506 n) := by
  ext j
  · simp [w099752]
  · by_cases e : j = i
    · subst e; simp [w099752]
    · simp [w099752, e]

theorem w307750 {N : w340506 n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (w099752 l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [w180692] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [w544532] using hN (0, Pi.single i 1)

theorem w050453 (r : ℝ) : ‖w244397 r‖ = 1 := by
  rw [w244397, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem w739347 {r : ℝ} (h : w244397 ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem w060287 (h : w021954 Ω) (a w : w340506 n) (l : (n →
    ℤ) × (n → ℤ)) :
    w360844 1 a (w498431 Ω) (w + w099752 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * w244397
      (-(w040172 (w099752 l) w : ℝ)) *
      w244397 ((2 * w040172 a (w099752 l) : ℝ) : ℂ) * w360844 1 a
        (w498431 Ω) w := by
  simp only [w360844, add_right_comm w (w099752 l), w510129 h]
  have e : w244397 ((1 : ℝ) * w040172 a (w + w099752 l)) * w244397
    (-(w040172 (w099752 l) (w + a) : ℝ)) =
      w244397 (-(w040172 (w099752 l) w : ℝ)) * w244397
        ((2 * w040172 a (w099752 l) : ℝ) : ℂ) * w244397
        ((1 : ℝ) * w040172 a w) := by
    rw [← w928827, ← w928827, ← w928827]
    congr 1
    rw [w100087, w100087, w464743 (w099752 l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * w498431 Ω (w + a)) * e

omit [DecidableEq n] in
theorem w702896 (a : w340506 n) {x y z w : w340506 n}
    (hs : x + y + z + w = 0) :
    w360844 1 a (w498431 Ω) x * w360844 1 a (w498431 Ω) y * w360844 1 a
      (w498431 Ω) z * w360844 1 a (w498431 Ω) w =
      w498431 Ω (a + x) * w498431 Ω (a + y) * w498431 Ω (a + z) * w498431 Ω (a + w) := by
  have e : w244397 ((1 : ℝ) * w040172 a x) * w244397 ((1 : ℝ) * w040172 a y) * w244397
    ((1 : ℝ) * w040172 a z) *
      w244397 ((1 : ℝ) * w040172 a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← w928827, ← w928827, ← w928827, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← w100087, ← w100087, ← w100087, hs, w497796]
    simp [w922061]
  simp only [w360844, add_comm _ a]
  linear_combination (w498431 Ω (a + x) * w498431 Ω (a + y) * w498431 Ω (a + z) * w498431 Ω
    (a + w)) * e

theorem w021954.w013624 (h : w021954 Ω)
    {a a' : w340506 n} {c : ℂ} (k : w456002 2 Ω a = c • w456002 2 Ω a') :
    ∃ l, a = a' + w099752 l := by
  classical
  obtain ⟨P, hP⟩ := h.w643088
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.w023966 even_two two_ne_zero a (by simpa using k)
  set F := w360844 1 a (w498431 Ω) with hF
  set G := w360844 1 a' (w498431 Ω) with hG
  set S : Set (w340506 n) :=
    {x | w498431 Ω (a + x) ≠ 0} ∩ {x | w498431 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (w959068 h a).inter (w959068 h a')
  have hd : Dense S :=
    (w658255 h a).inter_of_isOpen_left (w658255 h a')
    (w959068 h a)
  have w042989 : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (w660276 _) (by rw [add_comm]; exact hx.1)
  have w400965 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (w660276 _) (by rw [add_comm]; exact hx.2)
  let r : w340506 n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (w042989 x hx) (w400965 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    w526416 ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := w378932 h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← w702896 _ hs] at e1 e2
    have w694113 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := w400965 x hx
    have := w400965 y hy
    have := w400965 z hz
    have := w400965 w hw
    field_simp
    linear_combination w694113)
  let X : w340506 n → ℂ := fun x => χ x
  have w214124 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have w689064 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have w581521 : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have w778853 : X 0 = 1 := by
    have := w689064 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (w214124 0)
  obtain ⟨f, hf, w160708⟩ := h.w515119.w360844 h a
  obtain ⟨g, hg, eg⟩ := h.w515119.w360844 h a'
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
    rw [w581521 _ hz, hF, hG, w160708, eg, mul_div_mul_left _ _ (w660276 _), ← hP,
      P.apply_symm_apply,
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
  have w117843 : ∀ l,
    X (w099752 l) = w244397 ((2 * w040172 (a - a') (w099752 l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, w780697⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (w099752 l)).isOpenMap) ho).nonempty
    have e1 := w581521 _ w780697
    simp only [Homeomorph.coe_addRight] at e1
    rw [w689064, w581521 _ u1, hF, hG, w060287 h, w060287 h,
      ← hF, ← hG] at e1
    have e2 : w244397 ((2 * w040172 a (w099752 l) : ℝ) : ℂ) =
        w244397 ((2 * w040172 (a - a') (w099752 l) : ℝ) : ℂ) * w244397
          ((2 * w040172 a' (w099752 l) : ℝ) : ℂ) := by
      rw [← w928827, ← ofReal_add, ← mul_add, ← w757611, sub_add_cancel]
    rw [e2] at e1
    have := w042989 u u1
    have := w400965 u u1
    have := C.ne_zero
    have := w660276 (-(w040172 (w099752 l) u : ℝ))
    have := w660276 ((2 * w040172 a' (w099752 l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : w340506 n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [w689064, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (w214124 x)) (norm_ne_zero_iff.2 (w214124 y))]
  have w102596 : Continuous N := w673928.norm.log fun x => norm_ne_zero_iff.2 (w214124 x)
  have w314287 := w307750 (N := (N.toRealLinearMap w102596 : w340506 n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (w099752 l)‖ = 0
    rw [w117843, w050453, Real.log_one]
  have w250094 : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun w314287 x
    rw [← Real.exp_log (norm_pos_iff.2 (w214124 x)), this, Real.exp_zero]
  have w198598 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [w250094])) (P x) (P 0)
    simpa [w778853] using this
  have I : ∀ l, ∃ k : ℤ, w040172 (a - a') (w099752 l) = k :=
    fun l => w739347 (by rw [← w117843, w198598])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [w544532] at this
    simp [w040172] at this
    simp only [w099752, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [w180692] at this
    simp [w040172] at this
    simp only [w099752, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem w685640 (h : w021954 Ω) :
    AnalyticOnNhd ℂ (w798998 Ω) Set.univ :=
  w196187 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem w596115 (h : w021954 Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : v892385 n 2 → ℂ, ∀ z, ∑ i, e i * w638621 2 Ω z i =
      w798998 Ω (z + a) * w798998 Ω (z + b) * w798998 Ω (z + c) * w798998 Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := w378932 h even_two two_ne_zero hs'
  set K := w244397 (w903786 a.1 ⬝ᵥ P a + w903786 b.1 ⬝ᵥ P b + w903786 c.1 ⬝ᵥ P c +
    w903786 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := w660276 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.w332979, w498431, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    w897630] at e1
  have e2 : w244397 ((w903786 x.1 + w903786 a.1) ⬝ᵥ (P x + P a)) * w244397
    ((w903786 x.1 + w903786 b.1) ⬝ᵥ (P x + P b)) *
      w244397 ((w903786 x.1 + w903786 c.1) ⬝ᵥ (P x + P c)) * w244397
        ((w903786 x.1 + w903786 d.1) ⬝ᵥ (P x + P d)) =
      w244397 (2 ^ 2 * (w903786 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← w928827, ← w928827, ← w928827, ← w928827]
    congr 1
    have s1 : w903786 x.1 ⬝ᵥ P a + w903786 x.1 ⬝ᵥ P b + w903786 x.1 ⬝ᵥ P c +
      w903786 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : w903786 a.1 ⬝ᵥ P x + w903786 b.1 ⬝ᵥ P x + w903786 c.1 ⬝ᵥ P x +
      w903786 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← w897630,
        ← w897630,
        ← w897630, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [w903786, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have w465394 := w660276 (2 ^ 2 * (w903786 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero w465394 K0)
  have w694113 : w244397 (2 ^ 2 * (w903786 x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * w638621 2 Ω (P x) i =
      ∑ i, e i * (w244397 (2 ^ 2 * (w903786 x.1 ⬝ᵥ P x)) * w638621 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [w694113, e1, ← e2]
  ring

theorem w743897 (h : w021954 Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    w798998 Ω (z + w635763 Ω (w099752 l)) = κ * w244397
      (-2 * (w903786 (w099752 l).1 ⬝ᵥ z)) * w798998 Ω z := by
  obtain ⟨P, hP⟩ := h.w643088
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * w244397 (-(w903786 (w099752 l).1 ⬝ᵥ P
    (w099752 l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (w660276 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := w510129 h l x
  generalize w099752 l = y at e1 ⊢
  simp only [w498431, ← hP, map_add, Prod.fst_add, w897630] at e1
  have s : w903786 x.1 ⬝ᵥ P y = w903786 y.1 ⬝ᵥ P x - (w040172 y x : ℝ) := by
    have : w903786 x.1 ⬝ᵥ Ω *ᵥ w903786 y.1 = w903786 y.1 ⬝ᵥ Ω *ᵥ w903786
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, w903786 u ⬝ᵥ w903786 v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [w903786, dotProduct]
    simp only [hP, w635763, dotProduct_add, this, c1, w040172]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : w244397 ((w903786 x.1 + w903786 y.1) ⬝ᵥ (P x + P y)) * w244397
    (-(w903786 y.1 ⬝ᵥ P y)) *
      w244397 (-2 * (w903786 y.1 ⬝ᵥ P x)) = w244397 (-(w040172 y x : ℝ)) * w244397
        (w903786 x.1 ⬝ᵥ P x) := by
    rw [← w928827, ← w928827, ← w928827]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (w660276 ((w903786 x.1 + w903786 y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * w798998 Ω (P x)) * e2

omit [DecidableEq n] in
theorem w012163 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem w021954.w909107 (h : w021954 Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (w638621 2 Ω) z t = c • w638621 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.w643088
  have w464246 := w685640 h
  have w950310 : Differentiable ℂ (w798998 Ω) := differentiableOn_univ.1 w464246.differentiableOn
  have w269440 : Differentiable ℂ (w638621 2 Ω) := differentiableOn_univ.1
    (w377964 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (w798998 Ω) w t
  have w577489 : Differentiable ℂ D :=
    (differentiableOn_univ.1 w464246.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have w010263 : w798998 Ω ≠ 0 :=
    fun e => h.w071314 (funext fun a => by simp [w498431, e])
  have hd := w681862 w950310 w010263
  have ho : IsOpen {w | w798998 Ω w ≠ 0} := isOpen_ne_fun w950310.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := w526416 ho hd
    (h := fun w => Multiplicative.ofAdd (D w / w798998 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      w596115 h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((w012163 w950310 z (x - z) t).fun_mul (w012163 w950310 z
      (y - z) t)).fun_mul
      (w012163 w950310 z (u - z) t)).fun_mul (w012163 w950310 z (w - z) t)
    have w079641 := w012163 w269440 z 0 t
    simp only [add_zero, k] at w079641
    have w166225 := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 w079641 i).const_mul (e i)
    simp only [he] at w166225
    have w285968 := l1.unique w166225
    have w924829 : ∑ i, e i * (c • w638621 2 Ω z) i = c * ∑ i,
      e i * w638621 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [w924829, he] at w285968
    simp only [zero_smul, add_zero, add_sub_cancel] at w285968
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : w798998 Ω x ≠ 0 := hx
    have hy' : w798998 Ω y ≠ 0 := hy
    have hu' : w798998 Ω u ≠ 0 := hu
    have hw' : w798998 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination w285968)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have w645653 : ∀ w, w798998 Ω w ≠ 0 → N w = D w / w798998 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (w798998 Ω w)⁻¹ - C.toAdd) w :=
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
  have w685173 : ∀ l, N (w635763 Ω (w099752 l)) = Real.pi * I *
    (-2 * (w903786 (w099752 l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, w269957, hκ⟩ := w743897 h l
    have l1 := w012163 w950310 w (w635763 Ω (w099752 l)) t
    have w079641 := w012163 w950310 w 0 t
    simp only [add_zero] at w079641
    have w166225 : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (w903786 (w099752 l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (w903786 (w099752 l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (w903786 (w099752 l).1 ⬝ᵥ t)).const_add
        (w903786 (w099752 l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have w285968 := (w166225.cexp.const_mul κ).fun_mul w079641
    simp only [hκ, w244397] at l1
    have w924829 := l1.unique w285968
    simp only [zero_smul, add_zero] at w924829
    have hw' : w798998 Ω w ≠ 0 := hw
    have w503105 : w798998 Ω (w + w635763 Ω (w099752 l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero w269957 (w660276 _)) hw'
    have e1 := w645653 _ w503105
    rw [map_add, w645653 _ hw', hκ] at e1
    simp only [D, w924829, w244397] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (w903786 (w099752 l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (w903786 (w099752 l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have w763331 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := w685173 (0, Pi.single i 1)
    have e : w635763 Ω (w099752 (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [w544532]
      funext j
      by_cases e : j = i
      · subst e; simp [w635763, w903786, mulVec, dotProduct]
      · simp [w635763, w903786, mulVec, dotProduct, e]
    rw [e, w098477, w544532] at this
    simpa [w903786, dotProduct] using this
  funext i
  have := w685173 (Pi.single i 1, 0)
  rw [w098477, w763331, w180692] at this
  have e : w903786 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : w903786 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [w903786]
      · simp [w903786, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end w403962.w732699
