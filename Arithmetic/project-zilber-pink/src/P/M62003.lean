import P.M17976
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def w693447 (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def w395834 (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (w693447 K '' (U : Set (Matrix a b ℚ)))
def w606797 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem w255051 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : w427383 (w606797 Y) = Y := rfl
theorem w839261 {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : w427383 (X - Y) = w427383 X - w427383 Y := rfl
theorem w242126 {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : w427383 (c • X) = c • w427383 X := rfl
theorem w700150 {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    w693447 K (X * Y) = w693447 K X * w693447 K Y := Matrix.map_mul (f := Rat.castHom K)
theorem w230366 {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : w693447 K X = w693447 K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem w716265 {a b : Type} (X : Matrix a b ℤ) : w693447 ℂ (X.map Int.cast) = w646542 X := by ext; simp [w646542, w693447]
theorem w992755 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : w488775 fun _ => w693447 ℂ X := by
  obtain ⟨N, hN, m, h⟩ := w272588 fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem w488775.v343061 {a b : Type} {X : ℕ → Matrix a b ℂ} (h : w488775 X) (K : ℕ) : ∃ Y, X K = w693447 ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [w693447, w646542]
def v062926 (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * w427383 x = w427383 x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def v888293 {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem w354995 {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : v888293 π q ∈ v062926 π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem w366464 {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ w395834 K (v062926 π) ↔ w693447 K π * w427383 X = w427383 X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (w700150 π (w427383 y)).symm.trans (congrArg (w693447 K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • w693447 K (v888293 π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, w693447, v888293, w427383, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, w354995 h q, rfl⟩)
def w341183 (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem w832913 {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (v062926 π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (v062926 π) ((w341183 ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * w427383 x) = π * w427383 x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg w606797 hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem w536533 (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * w236842 ρ O = w236842 ρ O * π ∧ B = v062926 π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have w785338 : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint w785338).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => w785338 _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have w207706 : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * w427383 x = w427383 (f x) :=
    ⟨LinearMap.toMatrix' ((w341183 ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((w341183 ι ρ).symm.conj f) ((w341183 ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (w427383 x)ᵀ * (X * w427383 y) = (w427383 x)ᵀ * (Y * w427383 y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, w427383, v888293, one_apply] using congrFun (congrFun (h (v888293 1 p) (v888293 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (w207706 y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, w049976, w049976, w305027, w305027]
    have a : β _ _ = 0 := (w207706 y).2 _ (w207706 x).1
    have b : β _ _ = 0 := w785338 _ _ ((w207706 x).2 _ (w207706 y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg w606797 (h.symm.trans (hπ x))]; exact (w207706 x).1
theorem w147665 {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, w943200 fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : w943200 X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem w731992 {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def w209888 (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : w654583 ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * w871141 Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem w755921 {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} (D : w194980 Ω χ J Θ) (D' : w194980 Ω χ' J' w223361)
    (F : w930055 Ω Θ) (F' : w930055 Ω w223361) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → w654583 ι ρ ℤ}
    (M : w902096 Ω σ Θ w223361 (v.map ofReal) (v'.map ofReal) s s' U) (w833695 : s.IsSymm) (w229302 : s'.IsSymm) (pos : (-(w093127 Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (w513829 : ∀ b ∈ B, J * w693447 ℝ b ∈ w395834 ℝ B)
    (w573381 : v ∈ w395834 ℝ B) (hs : s ∈ w395834 ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → w654583 ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * w693447 ℝ X = w693447 ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + w693447 ℝ b₀ ∈ w395834 ℝ B' ∧ s' + (w693447 ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * w871141 Ω * w693447 ℂ b₀ -
        (w693447 ℂ b₀)ᵀ * w871141 Ω * v'.map ofReal)) ∈ w395834 ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (w488775 fun K => w693447 ℂ (b K)) ∧
      (w488775 fun K => w693447 ℂ (c K)) ∧
      (w943200 fun K => w792351 Ω 1 (w693447 ℂ b₀) (w693447 ℂ c₀) * w871141 (U K) - w792351 Ω 1 (w693447 ℂ (b K)) (w693447 ℂ (c K)) * w871141 (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (w488775 fun K => w693447 ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (w943200 fun K => w871141 (U K).toBlocks₁₁ * a - a' K * w871141 (U K).toBlocks₁₁) →
          w943200 fun K => w871141 (d K) * w209888 Ω t a (w693447 ℂ x) S - w209888 Ω t (a' K) (w693447 ℂ (x' K)) ((k K : ℂ) • S) * w871141 (d K) := by
  have w199858 : w693447 ℂ O = w871141 Ω := hO ▸ w716265 Ω
  have w385167 : w693447 ℝ O = w093127 Ω := by rw [hO]; ext; simp [w693447, w610740]
  have w232236 : (w871141 Ω)ᵀ = -w871141 Ω := by rw [← w425287, D.form.w313531, map_neg]
  have w321541 : w236842 ρ (w871141 Ω) * w236842 ρ (w871141 Ω) = -1 := by rw [w267958, ← map_mul, D.form.sq, map_neg, map_one, w275459]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, w236842 ρ (w871141 Ω) * X = w236842 ρ (w871141 Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, w321541] using congrArg (w236842 ρ (w871141 Ω) * ·) h
  have w797114 : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, w693447 ℝ π * w427383 X = w427383 X ↔
      w693447 ℂ π * w427383 (X.map ofReal) = w427383 (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, w693447, w427383, ← ofReal_inj]
  have w814766 : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ v062926 π ↔
      w693447 ℂ π * w427383 (w693447 ℂ x) = w427383 (w693447 ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (w700150 π (w427383 x)).symm.trans (congrArg (w693447 ℂ) h), fun h => w230366 ((w700150 π (w427383 x)).trans h)⟩
  have w477336 : ∀ x y : Matrix ι ρ ℚ, w693447 ℂ (yᵀ * O * x - xᵀ * O * y) =
      (w693447 ℂ y)ᵀ * w871141 Ω * w693447 ℂ x - (w693447 ℂ x)ᵀ * w871141 Ω * w693447 ℂ y := fun x y => by rw [← w199858]; ext; simp [w693447, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := w536533 B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.w313531]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ w395834 ℝ B, ((w693447 ℝ x)ᵀ * (w093127 Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← w385167, trace, mul_apply, w693447] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (w693447 ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (w513829 x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (w693447 ℝ x).col j) fun e => h0 (by simpa [w693447] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, w087246, -, rfl⟩ := w536533 L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have w747348 : ∀ {a : Type} [Fintype a] [DecidableEq a], w488775 fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using w741317 fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, w512847⟩ := w747348.v121055 (w992755 p)
  obtain ⟨Z, w512847⟩ := w512847 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => v888293 Zᵀ q + (v888293 Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * w646542 (μ q)).trace = n * ((1 - w693447 ℂ p) * w427383 (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - w693447 ℂ p) = w646542 Z from w512847]
      simp only [μ, v888293, w646542, w427383, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * w646542 (μ q)).trace = 0) ↔ w693447 ℂ p * w427383 X = w427383 X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show w427383 (X + X) = w427383 X + w427383 X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have w582664 : ∀ x y : Matrix ι ρ ℂ, (yᵀ * w871141 Ω * x - xᵀ * w871141 Ω * y).IsSymm := fun x y => by
    simp [IsSymm, w232236, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have w214359 : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (w871141 Ω * (y * ν))).trace =
      ((w427383 x)ᵀ * (w236842 ρ (w871141 Ω) * (w909851 ι ν * w427383 y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← w714309, w049976, w305027]; rfl
  have w260135 : (w693447 ℂ π)ᵀ * w236842 ρ (w871141 Ω) = w236842 ρ (w871141 Ω) * w693447 ℂ π := by
    have := congrArg (w693447 ℂ) p2
    rwa [w700150, w700150, show w693447 ℂ (w236842 ρ O) = w236842 ρ (w693447 ℂ O) from w613309 (Rat.castHom ℂ) O, w199858] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.v858588 D' V
  obtain ⟨π', b₀, w889891, w128421, r1, r2, w080042, e, w773159, hb, ε, H⟩ := w830114 D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (w992755 π) (by rw [← w700150, p1]) w260135 (by
      have a : w693447 ℂ π * (w236842 ρ (v708981 J) * w693447 ℂ π) = w236842 ρ (v708981 J) * w693447 ℂ π := by
        ext x y
        have := w797114.1 ((w366464 p1).1 (w513829 _ (w354995 p1 y)))
        rw [show (J * w693447 ℝ (v888293 π y)).map ofReal = v708981 J * v888293 (w693447 ℂ π) y by ext; simp [mul_apply, w693447, v888293, w399747],
          ← w049976] at this
        exact congrFun (congrFun this x) ()
      have b : (w236842 ρ (v708981 J))ᵀ * w236842 ρ (w871141 Ω) = -(w236842 ρ (w871141 Ω) * w236842 ρ (v708981 J)) := by
        simpa only [map_add, map_mul, w876050, w779682, w573015, w435620, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg v708981 (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * w236842 ρ (w871141 Ω)) a
      simp only [transpose_mul, mul_assoc, w260135, b] at c
      rw [← mul_assoc _ (w236842 ρ (w871141 Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (w236842 _ _),
        w260135, mul_assoc, mul_assoc, a, ← mul_assoc (w693447 ℂ π)ᵀ, w260135, mul_assoc _ (w693447 ℂ π)] at c
      exact (can _ _ c).symm) (w797114.1 ((w366464 p1).1 w573381))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← w260135, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (w582664 _ _)).2 (w477336 _ _ ▸ w814766.1 (hB _ (w354995 p1 x) _ (w354995 p1 y))) q
      rw [w731992 w232236 (μ := w646542 (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), w214359] at this
      exact this)) ((μ2 w833695).2 ((w366464 w087246).1 hs) q)
  obtain ⟨π', rfl⟩ := w889891.v343061 0
  obtain ⟨b₀, hb₀⟩ := w128421.v480196.v343061 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have w047157 : π' * π' = π' := w230366 ((w700150 _ _).trans r1)
  have w255098 : w693447 ℂ p * w693447 ℂ p = w693447 ℂ p := by rw [← w700150, w087246]
  choose! k hk using fun K (hK : 0 < K) => w405044 σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.w942729 D.form hk
  have w635820 := w741317 fun _ => Ω
  have bu := w741317 fun K => (U K).toBlocks₁₁
  have w034423 := w569865 fun K => w603971 (U K)
  have w932599 := w569865 fun K => w184759 (U K)
  have w277002 := w992755 b₀
  have w059403 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, w488775 X → w488775 fun K => w427383 (X K) := fun h =>
    h.w942729 (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have w168890 : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, w488775 X → w488775 fun K => w606797 (X K) := fun h =>
    h.w942729 (fun i j => (i, j)) fun _ _ => ()
  have w684843 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (w943200 fun K => w427383 (X K)) → w943200 X := fun h =>
    h.w942729 (fun i j => (i, j)) fun _ _ => ()
  have w362507 := ((w932599.add w932599.T).add (((w034423.T.mul w635820).mul w277002).v121055 ((w277002.T.mul w635820).mul w034423))).v964276 two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * w871141 Ω * w693447 ℂ b₀ - (w693447 ℂ b₀)ᵀ * w871141 Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have w618849 : w943200 fun K => (1 - w693447 ℂ p) * w427383 s₁ - (1 - w693447 ℂ p) * w427383 (((2 : ℕ) : ℂ)⁻¹ • (w646542 (w184759 (U K)) + (w646542 (w184759 (U K)))ᵀ +
      ((w646542 (w603971 (U K)))ᵀ * w871141 Ω * w693447 ℂ b₀ - (w693447 ℂ b₀)ᵀ * w871141 Ω * w646542 (w603971 (U K))))) :=
    w147665 fun q => (((H q).2.v964276 hn).v964276 two_pos).congr fun K _ => by
      ext
      simp only [w932147, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← w839261, ← w242126]
      refine congrArg (fun X => ((1 - w693447 ℂ p) * w427383 X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, w232236, w229302.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (w168890 (w563182 w618849 ((w747348.v121055 (w992755 p)).mul (w059403 w362507))).v480196).v343061 0
  replace hc₀ : w427383 (w693447 ℂ c₀) = -((1 - w693447 ℂ p) * w427383 s₁) := (congrArg w427383 hc₀).symm
  have m1 : s₁ + w693447 ℂ c₀ ∈ w395834 ℂ (v062926 p) := (w366464 w087246).2 (by
    rw [show w427383 (s₁ + w693447 ℂ c₀) = w427383 s₁ + w427383 (w693447 ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, w255098])
  have w518684 := w168890 (w889891.mul (w059403 w034423))
  have w756057 := w168890 ((w992755 p).mul (w059403 w362507))
  choose b hb' using w518684.v343061
  choose c hc' using w756057.v343061
  have ε' : w943200 fun K => w646542 (w603971 (U K)) + w693447 ℂ b₀ - w693447 ℂ (b K) := w684843 (ε.v480196.congr fun K _ => by
    rw [← hb']; ext; simp [w427383, w606797, Matrix.sub_mul]; ring)
  have w885632 := w684843 (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (w646542 (w184759 (U K)) + (w646542 (w184759 (U K)))ᵀ +
      ((w646542 (w603971 (U K)))ᵀ * w871141 Ω * w693447 ℂ b₀ - (w693447 ℂ b₀)ᵀ * w871141 Ω * w646542 (w603971 (U K)))) + w693447 ℂ c₀ - w693447 ℂ (c K)) (w618849.v480196.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * w427383 s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have w457948 : ∀ K, w871141 (w101995 (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = w101995 (w871141 (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [w101995, w899086, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), w943200 fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [w646542]⟩⟩
  simp only [hb', hc'] at w518684 w756057
  refine ⟨b₀, c₀, v062926 π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => w101995 (U K).toBlocks₁₁ 0 0 (k K) 0, w230366 (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (w366464 w047157).2 (w797114.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨w814766.2 (by rw [← hb', w255051, ← Matrix.mul_assoc, r1]), w814766.2 (by rw [← hc', w255051, ← Matrix.mul_assoc, w255098])⟩,
    w518684, w756057, (((w599064 w747348 w277002 (w992755 c₀)).w998765 n₁).add (w899788 (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul w635820).mul bu).v480196.congr fun K _ => ?_) ((w885632.add (((f₁.v121055 ((ε'.T.mul w635820).mul (w034423.add w277002))).v121055
        ((w518684.T.mul w635820).w998765 ε')).v964276 two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, w457948, w792351, w792351, w638834, w638834, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ w395834 ℂ (v062926 p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ w229302.add ((w582664 _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [w832913 w047157, w832913 p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, w693447] using w773159)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, w236842, blockDiagonal_apply, Fintype.sum_prod_type, w693447, w399747, ← ofReal_inj] using
      (congrFun (congrFun w080042 (i, j.1)) (i', j.2)).symm
  · have : π' * w236842 ρ a = w236842 ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, w236842, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * w427383 _ = w427383 _
    rw [← w049976, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * w427383 x = w427383 x from hx]
  · rw [w814766, w477336, ← μ2 (w582664 _ _)]
    intro q
    rw [w731992 w232236 (μ := w646542 (μ q)) ((μs q).map _), w214359, ← w814766.1 hx, ← w814766.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (w693447 ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (w693447 ℂ π'), ← Matrix.mul_assoc (_ * _) (w693447 ℂ π'), (H q).1]
    simp
  · rw [show w427383 ((v' + w693447 ℝ b₀).map ofReal) = w427383 (v'.map ofReal) - w427383 (-w693447 ℂ b₀) by ext; simp [w427383, w693447], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have w279451 := w168890 (w889891.mul (w059403 (bu.mul (w992755 x))))
    choose x' hx' using w279451.v343061
    have ex : w943200 fun K => w871141 (U K).toBlocks₁₁ * w693447 ℂ x - w693447 ℂ (x' K) := w684843 ((e.mul (w059403 (w992755 x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, w814766.1 hx, w049976]; rfl)
    refine ⟨x', k, fun K => w814766.2 (by rw [← hx', w255051, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using w279451,
      fun t a a' S h => (w899788 (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((w693447 ℂ x)ᵀ * w871141 Ω))
        (q' := fun K => -((w693447 ℂ (x' K))ᵀ * w871141 Ω) * w871141 (U K).toBlocks₁₁) h ex ((((w992755 x).T.w998765 e₄).v121055
          ((ex.T.mul w635820).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [w457948, w209888, w209888]
      generalize -((w693447 ℂ x)ᵀ * w871141 Ω) = q
      generalize -((w693447 ℂ (x' K))ᵀ * w871141 Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [w101995, mul_apply, one_apply, mul_comm]

end w810138.w994896
