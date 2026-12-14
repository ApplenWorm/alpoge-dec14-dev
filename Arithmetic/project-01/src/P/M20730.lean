import P.M64548
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex Filter Topology

theorem w958366 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem w287139 : ex 0 = 1 := by simp [ex]
theorem w714227 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem w158689 (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem w126440 {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem w001669 {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, w958366, w158689, mul_one]
theorem w623490 {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := w126440 (a := a - b) (mul_right_cancel₀ (w714227 b) (by rw [← w958366, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem w023310 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem w228187 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem w270026 : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem w424518 : Continuous ex := w270026.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w871141 : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def v708981 : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def w093127 : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem w899086 (X : Matrix ι ι ℤ) (i j : ι) : w871141 X i j = X i j := rfl
theorem w399747 (X : Matrix ι ι ℝ) (i j : ι) : v708981 X i j = X i j := rfl
theorem w610740 (X : Matrix ι ι ℤ) (i j : ι) : w093127 X i j = X i j := rfl
theorem w425287 (X : Matrix ι ι ℤ) : w871141 Xᵀ = (w871141 X)ᵀ := rfl
theorem w876050 (X : Matrix ι ι ℝ) : v708981 Xᵀ = (v708981 X)ᵀ := rfl
theorem w596012 (X : Matrix ι ι ℤ) : w093127 Xᵀ = (w093127 X)ᵀ := rfl
theorem w779682 (X : Matrix ι ι ℤ) : v708981 (w093127 X) = w871141 X := by ext i j; simp [w399747, w610740, w899086]
theorem w946478 (n : ℤ) (X : Matrix ι ι ℤ) : w871141 (n • X) = (n : ℂ) • w871141 X := by
  ext i j; rw [w899086, Matrix.smul_apply, Matrix.smul_apply, w899086]; simp

def w684624 {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def v054026 {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem w252276 {ι : Type} (m : ι → ℤ) (i : ι) : w684624 m i = m i := rfl
theorem w959317 {ι : Type} (n : ℤ) (m : ι → ℤ) : w684624 (n • m) = (n : ℂ) • w684624 m := by ext; simp [w252276]
theorem w313727 (X : Matrix ι ι ℤ) (m : ι → ℤ) : w871141 X *ᵥ w684624 m = w684624 (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, w899086, w252276]
theorem w647910 (X : Matrix ι ι ℝ) (m : ι → ℝ) : v708981 X *ᵥ v054026 m = v054026 (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, w399747, v054026]
def w091238 (ι : Type) : AddSubgroup (ι → ℂ) := w684624.range
def w276576 {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ w091238 ι
def w492462 {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem w854902 {ι : Type} (m : ι → ℤ) : w684624 m ∈ w091238 ι := ⟨m, rfl⟩
theorem w851842 (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ w091238 ι) : w871141 X *ᵥ v ∈ w091238 ι := by
  obtain ⟨m, rfl⟩ := h; rw [w313727]; exact w854902 _
theorem w006704 {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ w091238 ι) : (n : ℂ) • v ∈ w091238 ι := by
  obtain ⟨m, rfl⟩ := h; rw [← w959317]; exact w854902 _
theorem w841239 {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ w091238 ι) : (n : ℂ) • v ∈ w091238 ι := by
  simpa using w006704 (n : ℤ) h
theorem w449390 {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ w091238 ι) : (N' : ℂ) • v ∈ w091238 ι := by
  obtain ⟨e, rfl⟩ := hd
  have := w841239 e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem w866382 (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ w091238 ι) : c • w871141 X *ᵥ v ∈ w091238 ι := by
  rw [← mulVec_smul]; exact w851842 X h
theorem w276576.v153280 {ι : Type} {y : ι → ℂ} (h : w276576 y) : w492462 y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [w252276] at this
  rcases this with h | h
  · omega
  · exact h
theorem w276576.add {ι : Type} {x y : ι → ℂ} (hx : w276576 x) (hy : w276576 y) : w276576 (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (w449390 (Dvd.intro _ rfl) h) (w449390 (Dvd.intro_left _ rfl) h')⟩
theorem w750747 {ι : Type} {y : ι → ℂ} (h : y ∈ w091238 ι) : w276576 y := ⟨1, one_pos, by simpa using h⟩
theorem w276576.v964276 {ι : Type} {y : ι → ℂ} (h : w276576 y) {D : ℕ} (hD : 0 < D) : w276576 ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem w276576.mul {y : ι → ℂ} (h : w276576 y) (X : Matrix ι ι ℤ) : w276576 (w871141 X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, w866382 X h⟩
theorem w602175 {ι : Type} (r : ι → ℝ) : w492462 (v054026 r) := fun i => by simp [v054026]
theorem w492462.eq {ι : Type} {y : ι → ℂ} (h : w492462 y) : y = v054026 fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [v054026, h i]
omit [DecidableEq ι] in
theorem w272588 (q : ι → ℚ) : w276576 (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [w252276] using hn i⟩
omit [DecidableEq ι] in
theorem w098150 {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, w276576 y → P y) {y : ι → ℂ} (hy : w492462 y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (v054026 r)) _ (hP.preimage (f := v054026) (by unfold v054026; fun_prop)) fun q => ?_
  convert h _ (w272588 q) using 1
  ext i; simp [v054026]

def v407895 (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ w871141 Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem w537553 : v407895 Ω (x + y) z = v407895 Ω x z + v407895 Ω y z := by simp [v407895]
theorem w830697 : v407895 Ω x (y + z) = v407895 Ω x y + v407895 Ω x z := by simp [v407895, mulVec_add]
theorem w201544 : v407895 Ω (c • x) y = c * v407895 Ω x y := by simp [v407895]
theorem w163786 : v407895 Ω x (c • y) = c * v407895 Ω x y := by simp [v407895, mulVec_smul]
theorem w907494 : v407895 Ω 0 y = 0 := by simp [v407895]
theorem w646786 : v407895 Ω x 0 = 0 := by simp [v407895]
theorem w550969 (a : Matrix ι ι ℂ) : v407895 Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * w871141 Ω * a) *ᵥ y := by
  unfold v407895; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem w351397 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ w091238 ι) (hy : y ∈ w091238 ι) : ∃ n : ℤ, v407895 Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := w851842 Ω hy
  exact ⟨m ⬝ᵥ m', by unfold v407895; rw [← h]; simp [dotProduct, w252276]⟩
theorem w378713 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : w492462 x) (hy : w492462 y) : (v407895 Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, v407895, ← w779682, w647910]; simp [dotProduct, v054026]
structure w042895 (Ω : Matrix ι ι ℤ) : Prop where
  w313531 : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem w042895.v473848 {Ω : Matrix ι ι ℤ} (h : w042895 Ω) (x y : ι → ℂ) : v407895 Ω x y + v407895 Ω y x = 0 := by
  unfold v407895
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← w425287, h.w313531, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem w042895.v757872 {Ω : Matrix ι ι ℤ} (h : w042895 Ω) (x y : ι → ℂ) : v407895 Ω x (w871141 (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold v407895; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def w932335 {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem w932335.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : w932335 f) (h' : w932335 f') : w932335 (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem w932335.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : w932335 f) (h' : w932335 f') : w932335 (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem w090922 {ι : Type} (c : ℂ) : w932335 (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem w932335.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : w932335 f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    w932335 fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem w137909 {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : w932335 fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem w535535 (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : w932335 fun y => ex (-v407895 Ω x y / 2) := by
  convert w137909 (x ᵥ* w871141 Ω) (-1 / 2) using 3
  rw [v407895, dotProduct_mulVec]; ring
theorem w039570 {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem w932335.w710857 {ι : Type} {f : (ι → ℂ) → ℂ} (h : w932335 f) (h0 : ∀ y, w492462 y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := w039570 (h.2 (v054026 fun i => (y i).re) (v054026 fun i => (y i).im)) (fun x => h0 _ fun i => by simp [v054026]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [v054026]
omit [DecidableEq ι] in
theorem w932335.v867707 {f f' : (ι → ℂ) → ℂ} (h : w932335 f) (h' : w932335 f') (h0 : ∀ y, w276576 y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((w090922 (-1)).mul h')).w710857 (fun y hy => by
    have : f y = f' y := w098150 (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-v407895 Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem v043278 (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-v407895 Ω x y / 2) * f (y + x) := rfl
theorem w404298 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [v043278, w907494, w287139]
theorem w539369 {Ω : Matrix ι ι ℤ} (h : w042895 Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (v407895 Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [v043278, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← w958366, add_assoc, w537553, w830697]
  congr 2; linear_combination (-1 / 2) * h.v473848 x x'
theorem w570471 {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [v043278, w714227] using this
def v050344 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-v407895 Ω v y / 2) * f y
def v549765 (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | w932335 f ∧ ∀ v, v708981 J *ᵥ v = I • v → v050344 Ω f v}
  zero_mem' := ⟨w090922 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v w573381 y => by simp [h.2 v w573381 y, h'.2 v w573381 y, mul_add]⟩
  smul_mem' c f h := ⟨(w090922 c).mul h.1, fun v w573381 y => by simp [h.2 v w573381 y, mul_left_comm]⟩
theorem w993605 {Ω : Matrix ι ι ℤ} (h : w042895 Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ v549765 Ω J) (x : ι → ℂ) :
    L Ω x f ∈ v549765 Ω J := by
  refine ⟨(w535535 Ω x).mul (hf.1.comp LinearMap.id x), fun v w573381 y => ?_⟩
  rw [v043278, v043278, add_right_comm, hf.2 v w573381]
  simp only [← mul_assoc, ← w958366, w830697]
  congr 2; linear_combination (-1 / 2) * h.v473848 x v
theorem w870706 {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * w871141 Ω * a = w871141 Ω)
    (w513829 : a * v708981 J = v708981 J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ v549765 Ω J') : (fun y => f (a *ᵥ y)) ∈ v549765 Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v w573381 y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← w513829, ← mulVec_mulVec, w573381, mulVec_smul]) (a *ᵥ y)
  rw [w550969, ha] at this
  simpa [mulVec_add, v407895] using this
theorem w284096 {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * w871141 Ω * a = w871141 Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [v043278, v043278, w550969, ha, mulVec_add]; rfl
theorem v224196 {Ω : Matrix ι ι ℤ} (h : w042895 Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (w573381 : ∀ c : ℂ, v050344 Ω f (c • v)) (hw : v050344 Ω f w) : v407895 Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * v407895 Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, w573381 c, w573381 c, hw, ← mul_assoc, ← mul_assoc, ← w958366, ← w958366] at h1
  obtain ⟨n, hn⟩ := w623490 (mul_right_cancel₀ hy h1)
  simp only [w830697, w201544, w163786] at hn
  have h2 : c * v407895 Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.v473848 v w
  have := Int.cast_injective h3
  omega

end w810138.w994896
