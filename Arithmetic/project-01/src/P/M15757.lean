import P.M54694

set_option autoImplicit false

noncomputable section
namespace w810138.v028199.w123946
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def w646443 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def w067924 (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem w255262 (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    w067924 φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem w755921 {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem w748130 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (w673609 : U * E = E) (w041411 : E * U = 0)
    (hc : ∀ Y, w067924 φ E Y = 0) (h : w646443 φ U) : w646443 φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (w755921 ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) w673609
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) w041411
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨w747348, w583709⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) w747348 * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * w583709 + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem w522301 (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : w646443 φ U) : w646443 φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨w747348, w583709⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ w747348, by simpa [hσ, hφ] using congrArg σ w583709⟩

theorem w916938 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : w646443 φ U) (h' : w646443 φ U')
    (Y : 𝒜) : w067924 φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have w780697 : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have w991243 : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * w780697⟩
  obtain ⟨w087246, w105579⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) w991243 * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * w780697)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) w991243 * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = w970999 at *
  generalize φ ((1 - N) * Y * (1 + N)) = w749787 at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = w752523 at *
  have a1 : (1 - N) * w970999 = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : w970999 * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have w747348 : (1 + N) * w749787 = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * w087246
  have w583709 : w749787 * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(w105579 * (G * U))
  have c1 : (1 - N) * w752523 * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * w752523 * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have w915672 : N * w752523 - w752523 * N = 0 := w755921 (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine w755921 (w755921 ?_)
  rw [w255262]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - w747348 - w583709 - w915672

theorem w992252 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : w646443 φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def w326220 (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem v309051 (P : Matrix n n ℂ → Prop) (w081924 : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (w387345 : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 w081924 fun i j x => ?_
  have := w387345 x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def w488775 (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem w488775.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : w488775 A x) (h' : w488775 B y) :
    w488775 (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem w488775.v121055 {A B : Matrix n n ℂ} {x y : ℝ} (h : w488775 A x) (h' : w488775 B y) : w488775 (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem w488775.v987712 {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : w488775 Y y) : w488775 (w326220 d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem w724452 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : w488775 A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem w670324 (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem w954050 (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem w017541 {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : w488775 N b) (q : n × n) (i j : n) :
    ‖w067924 (w326220 d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := w724452 (w670324 q)
  have := (((h.mul hY).v121055 (hY.mul h)).v987712 hT hd).v121055
    ((h.mul (hY.v987712 hT hd)).v121055 ((hY.v987712 hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def w508730 (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem w508730.mul {A B : X → Matrix n n ℂ} (h : w508730 𝓡 A) (h' : w508730 𝓡 B) : w508730 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem w508730.v121055 {A B : X → Matrix n n ℂ} (h : w508730 𝓡 A) (h' : w508730 𝓡 B) : w508730 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem w508730.v987712 {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : w508730 𝓡 Y) : w508730 𝓡 fun x => w326220 (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [w326220]

omit [Fintype n] [DecidableEq n] in
theorem w543251 {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : w508730 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev w932084 (g : ℕ) := Fin g ⊕ Fin g
abbrev w202744 (g : ℕ) := (w932084 g × w932084 g) × (w932084 g × w932084 g)

def w732858 : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (w932084 g) (w932084 g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def w018871 (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (w932084 g) (w932084 g) ℂ := fromBlocks 1 (-τ) 0 0

theorem w489481 (s : Matrix (Fin g) (Fin g) ℂ) : w732858 s = fromBlocks 0 s 0 0 := rfl

theorem w356045 (τ s : Matrix (Fin g) (Fin g) ℂ) : w018871 (τ + s) = w018871 τ - w732858 s := by
  rw [eq_sub_iff_add_eq, w018871, w018871, w489481, fromBlocks_add]
  simp

theorem w052353 (τ σ : Matrix (Fin g) (Fin g) ℂ) : w018871 τ * w018871 σ = w018871 σ := by
  simp [w018871, fromBlocks_multiply]

theorem w412303 (τ s : Matrix (Fin g) (Fin g) ℂ) : w018871 τ * w732858 s = w732858 s := by
  simp [w018871, w489481, fromBlocks_multiply]

theorem w252158 (τ s : Matrix (Fin g) (Fin g) ℂ) : w732858 s * w018871 τ = 0 := by
  simp [w018871, w489481, fromBlocks_multiply]

theorem w061340 (s t : Matrix (Fin g) (Fin g) ℂ) : w732858 s * w732858 t = 0 := by
  simp [w489481, fromBlocks_multiply]

theorem w540166 (i j : w932084 g) : w018871 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    w018871 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact w954050 i j
  all_goals simp [w018871]

theorem w039977 {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : w488775 s x) : w488775 (w732858 s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [w489481, h.1, h.2]

theorem w729360 {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : w508730 𝓡 s) :
    w508730 𝓡 fun x => w732858 (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem w365147 (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have w557112 : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y w557112, nonsing_inv_mul y w557112, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y w557112, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem w012636 (d : w202744 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (w795422 : ∀ a b, |(τ a b).re| ≤ 1)
    (w588651 : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : w646443 (w326220 fun e => (d e : ℂ)) (w018871 τ)) :
    ∃ N, w488775 N (1 + Fintype.card (w932084 g) * (Fintype.card (w932084 g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, w067924 (w326220 fun e => (d e : ℂ)) (w732858 τ) Y = w067924 (w326220 fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := w365147 _ c hc w588651
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have w837062 : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (w018871 τ) = w018871 (x + -H) := by
    ext (a | a) (b | b)
    · simp [w018871, one_apply, apply_ite]
    · apply Complex.ext <;> simp [w018871, x, H]
    · simp [w018871]
    · simp [w018871]
  have h' := w522301 _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [w326220]) _ h
  rw [e2] at h'
  let G : Matrix (w932084 g) (w932084 g) ℂ := fromBlocks 0 0 H' 0
  have g1 : w732858 H * G = w018871 0 := by simp [G, w018871, w489481, fromBlocks_multiply, hH]
  have g2 : G * w732858 H = 1 - w018871 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, w018871, w489481, fromBlocks_multiply, w837062, fromBlocks_add]
  have w456038 := w052353 0 x
  have w475049 := w052353 x 0
  have w303567 := w412303 0 H
  have hz := w916938 _ (w018871 τ) (w018871 (x + -H)) G ((1 - w018871 x) * G * w018871 x + w732858 H) (w052353 _ _) (w052353 _ _)
    (by
      rw [e1, w356045, w356045, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - w018871 x) * g2) - g1 * (w018871 x + w732858 H) - w456038 - w475049 - w303567)
    (by
      rw [e1, w356045, w356045, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - w018871 x) * g2) - g1 * (w018871 x - w732858 H) - w456038 - w475049 + w303567) h h'
  have w279451 : w488775 (w732858 x) 1 := w039977 ⟨zero_le_one, fun a b => by simpa [x] using w795422 a b⟩
  have w091210 : w488775 (w018871 x) (1 + 1) := by
    rw [← zero_add x, w356045]
    exact (w724452 w540166).v121055 w279451
  have bG : w488775 G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨w732858 x - (1 - w018871 x) * G * w018871 x, ?_, fun Y => ?_⟩
  · have := w279451.v121055 (((((w724452 w954050).v121055 w091210)).mul bG).mul w091210)
    convert this using 1
    ring
  · have : w732858 τ = (w732858 x - (1 - w018871 x) * G * w018871 x) + ((1 - w018871 x) * G * w018871 x + w732858 H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem w981906 (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    v918804 w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [v918804, Matrix.sum_apply]

theorem w434081 (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : v918804 w (s + t) = v918804 w s + v918804 w t := by
  simp only [w981906, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem w647539 (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : w202744 g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : w202744 g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, v957874 A s = 0 → w646443 (w326220 fun e => (d e : ℂ)) (w018871 (v918804 w ζ)) →
        w646443 (w326220 fun e => (d e : ℂ)) (w018871 (v918804 w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(v918804 w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (v918804 w ζ).map Complex.im *ᵥ m) →
        w646443 (w326220 fun e => (d e : ℂ)) (w018871 (v918804 w ζ)) → ‖v957874 A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, w779527⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (w932084 g) * (Fintype.card (w932084 g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (w932084 g × w932084 g) * Fintype.card (w932084 g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have w404670 : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : w202744 g) j, ∃ z : ℤ, (z : ℂ) =
      w067924 (w326220 fun e => (d e : ℂ)) (w732858 (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : w508730 𝓡 fun _ => w732858 (W j) := w729360 fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : w508730 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (w932084 g) (w932084 g) ℂ) := w543251 (w670324 k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (w508730.v987712 a3 ((a1.mul a2).v121055 (a2.mul a1))).v121055
      ((a1.mul (w508730.v987712 a3 a2)).v121055 ((w508730.v987712 a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, v957874 A s k =
      w067924 (w326220 fun e => (d e : ℂ)) (w732858 (v918804 w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [v957874, hA, w981906, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := w017541 w404670 hd' (w039977 (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) w404670)
  · rw [w434081, w356045]
    refine w748130 _ _ _ (w061340 _ _) (w412303 _ _) (w252158 _ _) ?_ h
    refine v309051 _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := w012636 d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := w017541 w404670 hd' hN k.1 k.2.1 k.2.2
    rw [en, w779527] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) w404670)

theorem w371055 (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × w202744 g → MvPolynomial (w202744 g ⊕ Fin K) ℂ,
      ∀ d ζ, v667774 R d ζ ↔ w646443 (w326220 d) (w018871 (v918804 w ζ)) := by
  let ev : MvPolynomial (w202744 g ⊕ Fin K) ℂ →+* ((w202744 g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (w202744 g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : w508730 ev.range fun x => w018871 (v918804 w x.2) := by
    have : w508730 ev.range fun x => w018871 0 - w732858 (v918804 w x.2) := (w543251 w540166).v121055 (w729360 fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, v918804]⟩)
    simpa only [← w356045, zero_add] using this
  have a2 := (w543251 w954050).v121055 a1
  have a3 : ∀ q : w932084 g × w932084 g, w508730 ev.range fun _ => (single q.1 q.2 1 : Matrix (w932084 g) (w932084 g) ℂ) :=
    fun q => w543251 (w670324 q)
  choose w669257 h0 using fun k : w202744 g =>
    (a1.mul (w508730.v987712 a0 ((a3 k.1).v121055 ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose w588463 h1 using fun k : w202744 g => a1.mul (w508730.v987712 a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose w678882 h2 using fun k : w202744 g => (w508730.v987712 a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![w669257 l.2, w588463 l.2, w678882 l.2] l.1, fun d ζ => ?_⟩
  rw [w992252 _ _ (w052353 _ _)]
  constructor
  · intro h
    refine v309051 _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - w018871 (v918804 w ζ) * (Y + Y') * (1 - w018871 (v918804 w ζ)) =
          (Y - w018871 (v918804 w ζ) * Y * (1 - w018871 (v918804 w ζ))) +
            (Y' - w018871 (v918804 w ζ) * Y' * (1 - w018871 (v918804 w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end w810138.v028199.w123946
