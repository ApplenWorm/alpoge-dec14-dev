import P.M74086

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix Complex w581521 w581521.L Set
open w228282 (v708981)
open NormedSpace (exp)
variable {n k : ℕ} {D : w194980 n} {y y₀ v v' v₀ t Y : w295602 n ℝ} {s s' s₀ μ μ₀ : w295602 n ℂ} {a a' b : w427199 n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : w295602 n R}
theorem w320271 {M N : w427199 n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := w231635 fun u => by
  rw [← v989340 (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (v674970 u), h _ _ (v881710 u), h _ _ (w066881 u)]
theorem w420133 (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := w320271 (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact v579514 (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact w361513 h (w361513 h (w361513 h m)))
theorem w216059 (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := w320271 (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact v579514 (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact w361513 h (w361513 h' m))
theorem w340815 (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using w361513 h h'
theorem w154881 (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := w361513 (j := 1) (k := 1) h h'
theorem w689942 (h : x ∈ G D R (k + 1)) : w825663 D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (w535527 (D := D) (R := R))
  simp only [← mulVec_mulVec, w306240.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem w344000 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : w295602 n ℝ) : v708981 A *ᵥ v337716 x = v337716 (A *ᵥ x) := (w801708 A x).symm
theorem w843244 (x : w295602 n ℝ) : v708981 (ad D.L ℝ x) = ad D.L ℂ (v337716 x) := (w108612 x).symm
theorem w867569 (x u : w295602 n ℝ) : ad D.L ℂ (v337716 x) *ᵥ v337716 u = v337716 (ad D.L ℝ x *ᵥ u) := by rw [← w843244, w344000]
theorem w919851 : v337716 (v508012 ℝ D.w) = v508012 ℂ D.w := w532245 ofRealHom _
theorem w178345 : v708981 (1 : w427199 n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem w355267 {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : w295602 n ℂ) : f ∘ (v708981 A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [v708981, mulVec, dotProduct, ← real_smul]
theorem w846690 (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [w306240, ← w355267, show v708981 (W D ℝ) = W D ℂ from w157042 ofRealHom, w306240.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem w995578 (x : w295602 n ℂ) : x = v337716 (reLm ∘ x) + I • v337716 (imLm ∘ x) := funext fun i => by simp [v337716, mul_comm I]
theorem w410487 : w954675 D.L a ↔ w954675 D.L (v708981 a) := ⟨fun h x => by
    have : ∀ u, v708981 a * ad D.L ℂ (v337716 u) = ad D.L ℂ (v708981 a *ᵥ v337716 u) * v708981 a := fun u => by rw [w344000, ← w843244, ← w843244, ← w203413, h, w203413]
    rw [w995578 x, mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => w211988 (by rw [w203413, w203413, w843244, w843244, h, w344000])⟩
theorem w986581 (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : v708981 a *ᵥ s = s := by
  rw [w995578 s, mulVec_add, mulVec_smul, w344000, w344000, f _ (w846690 _ h), f _ (w846690 _ h)]
def w485201 (D : w194980 n) (v : w295602 n ℝ) : w427199 n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem w880670 (v : w295602 n ℝ) : v708981 (w485201 D v) = e2 D (v337716 v) := by
  change ofRealHom.mapMatrix _ = _
  rw [w485201, map_add, map_add, map_one, w687205, map_pow, e2, w108612]; rfl
theorem w461977 (h : ad D.L ℂ s ^ 3 = 0) : w954675 D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨w226215 h, by rw [e2, e2, w846479]; exact w083234 h⟩
theorem w669223 (v : w295602 n ℝ) : v337716 (-v) = -v337716 v := map_neg (w228811 n) v
theorem w041534 : v337716 (0 : w295602 n ℝ) = 0 := map_zero (w228811 n)
theorem w690027 (h : v ∈ G D ℝ (k + 1)) : w954675 D.L (w485201 D v) ∧ w485201 D v * w485201 D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, w485201 D v *ᵥ s = s :=
  ⟨w410487.2 (w880670 (D := D) v ▸ (w461977 (w420133 (v801397 h))).1), w211988 (by rw [w203413, w880670, w880670, w669223, (w461977 (w420133 (v801397 h))).2, w178345]),
    fun s m => by simp [w485201, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, v579514 (show _ ∈ G D ℝ (k + 3) from w361513 (k := 2) h m)]⟩
theorem w860873 (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, w216059 h h, smul_zero, add_zero]
def m₀ (D : w194980 n) (y : w295602 n ℝ) : w295602 n ℂ := -I • v337716 y - (2 : ℂ)⁻¹ • v508012 ℂ D.w
theorem w297740 (y v : w295602 n ℝ) (s : w295602 n ℂ) : w539019 D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (v337716 v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← w880670]
  exact congrArg (((1 + ad D.L ℂ s) * v708981 (w485201 D v)) *ᵥ ·) (funext fun i => by simp [m₀, v337716, v508012, div_eq_inv_mul])
theorem w950353 (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : w539019 D y v s = m₀ D y + (I • ad D.L ℂ (v337716 y) *ᵥ v337716 v + (2 : ℂ)⁻¹ • v337716 v) +
    ((I / 2) • ad D.L ℂ (v337716 v) *ᵥ ad D.L ℂ (v337716 y) *ᵥ v337716 v + s) := by
  obtain ⟨a, b, c⟩ := w175670 h w573381 hs
  rw [m₀, ← a, ← b, ← c, v989340]
theorem w072619 (h : v229830 D y) (hs : s ∈ G D ℂ 2) : w539019 D y 0 s = m₀ D y + s := by simp [w950353 h (zero_mem _) hs, w041534]
theorem w609786 (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ w539019 D y v s = w539019 D y v (s' + s) := by
  rw [w297740, w297740, mulVec_mulVec, add_mul, mul_add, mul_add, w216059 hs' hs, w512220]
  congr 1; noncomm_ring
theorem w962095 (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (v337716 v') *ᵥ w539019 D y v s = w539019 D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (v337716 v') *ᵥ v337716 v) := by
  have a := v801397 (k := 0) h.1
  have b := v801397 w573381
  have c := v801397 hv'
  have j := (v511422 _ _ _).symm.trans (w454538 (w851052 h) (v337716 y) (w154881 c b))
  rw [w991797 h, w605519 (_ *ᵥ _)] at j
  rw [w950353 h w573381 hs, w950353 h (add_mem hv' w573381) (add_mem hs (Submodule.smul_mem _ _ (w154881 c b))), show v337716 (v' + v) = v337716 v' + v337716 v from
    map_add (w228811 n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, w212288 c,
    w605519 (v337716 v') (v337716 y), w567354, w512220, w928704 c hs, w928704 c (w154881 b (w340815 a b)), w928704 c (w154881 c (w340815 a b)), w928704 c (w154881 c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem w661468 (ha : w954675 D.L a) (w : a *ᵥ v508012 ℝ D.w = v508012 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    v708981 a *ᵥ w539019 D y v s = w539019 D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [w297740, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (v708981 a), mulVec_sub (v708981 a),
    mulVec_smul (v708981 a), (w410487.1 ha).w059037, ← w919851, w344000, w, w986581 f hs]
theorem w667625 (ha : w954675 D.L a) (w : a *ᵥ v508012 ℝ D.w = v508012 ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [w306240, ← mulVec_smul, ← w306240.1 m, W, ha.w059037, w]
theorem w984125 (ha : w954675 D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ v202846 D μ₀, v708981 a *ᵥ μ ∈ v202846 D μ₀)
    (m' : ∀ μ ∈ v202846 D μ₀, v708981 a' *ᵥ μ ∈ v202846 D μ₀) : w323984 D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show v708981 a *ᵥ _ = μ by rw [mulVec_mulVec, ← w203413, e, w178345, one_mulVec]⟩⟩
theorem w830728 (h : w323984 D μ₀ a) (m : μ ∈ v202846 D μ₀) : v708981 a *ᵥ μ ∈ v202846 D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem v449048 (h : w323984 D μ₀ a) : w323984 D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine w984125 (w954675.v308409 h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => w830728 h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change v708981 _ *ᵥ v708981 a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← w203413, e, w178345, one_mulVec]
theorem w165106 (h : w323984 D μ₀ a) (h' : w323984 D μ₀ b) : w323984 D μ₀ (a * b) :=
  w984125 (a' := b⁻¹ * a⁻¹) (w954675.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [w203413, ← mulVec_mulVec]; exact w830728 h (w830728 h' q))
    fun μ q => by rw [w203413, ← mulVec_mulVec]; exact w830728 (v449048 h') (w830728 (v449048 h) q)
theorem w069774 : w323984 D μ₀ 1 :=
  w984125 (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [w178345]) (by simp [w178345])
theorem w296739 (w : w247045 D) (w279962 : Y ∈ G D ℝ 0) (w590009 : w731930 D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ v508012 ℝ D.w = v508012 ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨w627236 (by rw [w212288 w279962]; simp), fun s m => w627236 (by rw [w454538 w _ m, w590009]; simp)⟩
theorem w128693 (w279962 : Y ∈ G D ℝ 0) (w590009 : w731930 D ℝ Y = 0) (m : y ∈ w686899 D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ w686899 D y₀ := by
  rw [w686899, connectedComponentIn_eq m]
  refine (isPreconnected_range ((w986255 (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := w296739 (w851052 (w686899.v451400 m)) ((G D ℝ 0).smul_mem t w279962) (by rw [w731930, smul_dotProduct, ← w731930, w590009, smul_zero])
  exact w758509 (L := D.L) t Y ▸ (w754151 (w206903 _) (w755093 _) this.1 this.2 (w686899.v451400 m)).1
theorem w688422 (h : v229830 D y₀) (m : y ∈ w686899 D y₀) : ∃ Y ∈ G D ℝ 0, w731930 D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := v179057 D
  obtain ⟨Z, -, -, e⟩ := (w764984 k L' _ (A.w715738 h)).2.2.2.2.2.1 _ (A.v357690 h m)
  obtain ⟨Y, w279962, w590009, rfl⟩ : ∃ Y ∈ G D ℝ 0, w731930 D ℝ Y = 0 ∧ w246276 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.w429588 Z) ((G D ℝ 0).smul_mem _ w579066),
    by rw [w284523, w065835 (w851052 h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.w661122, A.w676887, smul_zero, sub_zero]⟩
  exact ⟨Y, w279962, w590009, (A.v754893 h).injOn m (w128693 w279962 w590009 (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.w812465 (A.w195741 Y)]))⟩
section
variable (h : v229830 D y₀) (w573381 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h w573381 hs
theorem w596545 (m : s ∈ G D ℂ 2) (q : μ ∈ v202846 D (w539019 D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ v202846 D (w539019 D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (w176196 h w573381 hs).1 q
  exact (w176196 h w573381 hs).2 ⟨y, a, v, b, _, add_mem m c, w609786 c m⟩
theorem w992055 (m : v ∈ G D ℝ 1) : w323984 D (w539019 D y₀ v₀ s₀) (w485201 D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ v202846 D (w539019 D y₀ v₀ s₀), v708981 (w485201 D v) *ᵥ μ ∈ v202846 D (w539019 D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (w176196 h w573381 hs).1 q
    exact (w176196 h w573381 hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (w154881 (v801397 m) (v801397 b))),
      by rw [w880670, w962095 (w686899.v451400 a) b c m]⟩
  exact w984125 (w690027 m).1 (w690027 m).2.1 (w690027 m).2.2 (this _ m) (this _ (neg_mem m))
theorem w193516 (m : t ∈ G D ℝ 2) : w323984 D (w539019 D y₀ v₀ s₀) (w485201 D t) :=
  w984125 (w690027 m).1 (w690027 m).2.1 (w690027 m).2.2 (fun _ q => by rw [w880670, w860873 (v801397 m)]; exact w596545 h w573381 hs (v801397 m) q)
    fun _ q => by rw [w880670, w860873 (v801397 (neg_mem m))]; exact w596545 h w573381 hs (v801397 (neg_mem m)) q
theorem w419417 (w279962 : Y ∈ G D ℝ 0) (w590009 : w731930 D ℝ Y = 0) : w323984 D (w539019 D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, w731930 D ℝ Y = 0 → ∀ μ ∈ v202846 D (w539019 D y₀ v₀ s₀), v708981 (exp (ad D.L ℝ Y)) *ᵥ μ ∈ v202846 D (w539019 D y₀ v₀ s₀) :=
    fun Y w279962 w590009 μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (w176196 h w573381 hs).1 q
      have := w296739 (w851052 h) w279962 w590009
      exact (w176196 h w573381 hs).2 ⟨_, w128693 w279962 w590009 a, _, w667625 (w206903 _) this.1 b, s, c, w661468 (w206903 _) this.1 this.2 c⟩
  exact w984125 (w206903 _) (w755093 _) (w296739 (w851052 h) w279962 w590009).2 (this Y w279962 w590009)
    (w846479 (L := D.L) Y ▸ this _ (neg_mem w279962) (by rw [w731930, neg_dotProduct, ← w731930, w590009, neg_zero]))
end
theorem w665068 (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : v708981 (w485201 D v) *ᵥ w539019 D y 0 s = w539019 D y v s := by
  rw [w880670, w962095 h (zero_mem _) hs w573381]; simp [w041534]
theorem w426179 (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : v708981 (w485201 D (-v)) *ᵥ w539019 D y v s = w539019 D y 0 s := by
  rw [← w665068 h w573381 hs, mulVec_mulVec, ← w203413, mul_eq_one_comm.1 (w690027 w573381).2.1, w178345, one_mulVec]
theorem w253159 (h₀ : μ₀ ∈ w715738 D) (q : μ ∈ v202846 D μ₀) :
    ∃ a s, w323984 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (v708981 a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, w573381, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (w176196 h w573381 hs).1 q
  obtain ⟨Y, w279962, w590009, rfl⟩ := w688422 h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := w296739 (w851052 h) w279962 w590009
  refine ⟨_, s - s₀, w165106 (w992055 h w573381 hs b) (w165106 (w419417 h w573381 hs w279962 w590009) (w992055 h w573381 hs (neg_mem (s := G D ℝ 1) w573381))), m, ?_⟩
  change _ = _ *ᵥ w539019 D y₀ v₀ s₀
  rw [← mulVec_mulVec, w609786 hs m, sub_add_cancel, w203413, w203413, ← mulVec_mulVec, ← mulVec_mulVec, w426179 h w573381 c,
    w661468 (w206903 _) this.1 this.2 c, mulVec_zero, w665068 (w686899.v451400 a) b c]
end w175273.S
