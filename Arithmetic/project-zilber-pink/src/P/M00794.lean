import P.M92669

set_option autoImplicit false
noncomputable section
namespace w174642.w990842
open Matrix Complex v805736 Finset w174642.B
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w973823 w753698 w800264 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

theorem w379283 {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem w038201 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {A : v460876 g ℝ} (a : w238469 A) (n : A ≠ 0) :
    0 < (A * (w040329 τ * A * w040329 τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine w379283 p ?_ n
  unfold w238469 at a
  unfold w814766
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * w040329 τ - a * w040329 τ

variable (L) in
abbrev w456816 (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem w735293 {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * w456816 L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, w456816, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : v748001 L J₀ g m)

theorem w653808 {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ w715738 L) :
    ∃ π : v460876 g R →ₗ[R] Fin n → R, ∀ x w, π (w258383 R c x + w982633 R c w) = x := by
  obtain ⟨p, hp⟩ := ((w982633 R c).range.mkQ ∘ₗ w258383 R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact w845838 c h₀ (fun _ => Commute.zero_left _) (w384556 c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (w982633 R c).range.mkQ, fun x w => ?_⟩
  have : (w982633 R c).range.mkQ (w982633 R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem w275349 (w285968 : w129794) {𝔥 : Lie g} (h : w810138.w522554 𝔥) {Y : v460876 g ℝ} (y : Y ∈ w398963 𝔥) : w238469 Y := by
  obtain ⟨𝔰, h1, h2⟩ := (w285968 g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem w320835 (w285968 : w129794) (y : Fin n → ℝ) : w238469 (w258383 ℝ c y) :=
  w275349 w285968 (w771417 c w285968) ((w990276 c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def w589363 (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem w742341 (x y : Fin n → R) : x ⬝ᵥ w589363 c R *ᵥ y = (w258383 R c x * w258383 R c y).trace := by
  rw [w258383, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem w409951 : (w589363 c R)ᵀ = w589363 c R := Matrix.ext fun i j => by
  rw [transpose_apply, w589363, of_apply, of_apply, trace_mul_comm]
theorem w566642 (x : Fin n → R) : (ad L R x)ᵀ * w589363 c R + w589363 c R * ad L R x = 0 := w307637 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w742341, w742341,
    w566162, w566162, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (w258383 R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.v463679 x * c.v463679 x = -1)
include s
theorem w416130 (y : Fin n → ℝ) : w258383 ℝ c (w456816 L x *ᵥ y) = -(c.v463679 x * w258383 ℝ c y * c.v463679 x) := by
  have e := w573169 c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← w573169]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.v463679 x - c.v463679 x * e + s * w258383 ℝ c y + w258383 ℝ c y * s

theorem w778835 : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : w456816 L x * ad L ℝ x = -ad L ℝ x := w307637 fun u y => congrArg _ (w884941 c (by
    have e := w573169 c x y
    rw [← mulVec_mulVec, w416130 c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.v463679 x * e * c.v463679 x - e - s * w258383 ℝ c y * c.v463679 x + c.v463679 x * w258383 ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [w456816, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem w333101 (y : Fin n → ℝ) : ad L ℝ y * w456816 L x = w456816 L x * ad L ℝ (w456816 L x *ᵥ y) :=
  w307637 fun u v => congrArg _ (w884941 c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w566162, w416130 c s, w416130 c s, w566162, w416130 c s]
    linear_combination (norm := noncomm_ring) c.v463679 x * w258383 ℝ c v * c.v463679 x * w258383 ℝ c y * s
      - s * w258383 ℝ c y * c.v463679 x * w258383 ℝ c v * c.v463679 x))
end

variable {c}
theorem w479350 (l1 : v804937) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) : c.v463679 x * c.v463679 x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem w179971 (l1 : v804937) (w285968 : w129794) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) : (-(w589363 c ℝ * w456816 L x)).PosDef :=
  .of_dotProduct_mulVec_pos (w735293 (w409951 c) (w566642 c x)) fun y w253539 => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w742341, w416130 c (w479350 l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact w038201 l1 h.1.1 (w320835 c w285968 y) fun e => w253539 (w884941 c (e.trans (map_zero _).symm))

theorem w241452 (l1 : v804937) (w285968 : w129794) (h₀ : J₀ ∈ w715738 L) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) : x ∈ w715738 L :=
  ⟨w778835 c (w479350 l1 h), .of_dotProduct_mulVec_pos (w735293 w804354 (w650301 x)) fun y w253539 => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w891079, ← trace_neg, ← mul_neg]
    refine w379283 (w179971 l1 w285968 h) ?_ fun e => w253539 (w128633 h₀ e)
    have a := w566642 c y
    have b := w333101 c (w479350 l1 h) y
    change _ = _ * -ad L ℝ (w456816 L x *ᵥ y)
    generalize ad L ℝ (w456816 L x *ᵥ y) = E at *
    generalize w456816 L x = θ at *
    linear_combination (norm := noncomm_ring) w589363 c ℝ * b - a * θ⟩

variable (c)
def w446746 : Lie g := { (w258383 ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, w566162 c x y⟩ }

theorem w170761 {k : ℕ} (𝔨 : Lie g) (v : Fin k → v460876 g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ w398963 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (w398963 𝔨).sum_mem fun i _ => (w398963 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem w842633 (Y : v460876 g ℝ) : Y ∈ w398963 (w446746 c) ↔ ∃ x, w258383 ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (w258383 ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (w030402 c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact w170761 (w446746 c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem w809214 (l1 : v804937) (w285968 : w129794) (w497427 : w973823) (w811016 : w753698) {τ : w300491 g} (h : τ ∈ v232593 c.v674267) : ∃ x, c.w878349 τ x := by
  have o := w481098 c l1
  obtain ⟨N, e, -⟩ := (w811016 g c.τ₀).2.1 _ (v620471 w285968 o)
  have N' : w496948 (w446746 c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => w771417 c w285968 A ((w512826 c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (w842633 c _).2 (by rw [o.2, ← a, w030402, w573169, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (w842633 c _).1 (((w497427 g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [w834791 l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (w842633 c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [w290572, map_add, map_smul, hy, o.2, w290572]
  module

theorem w372124 (l1 : v804937) (w285968 : w129794) (w497427 : w973823) (w811016 : w753698) (a3 : w800264) : w188430 := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := w653808 (R := ℝ) c h₀
  have w737203 := w481098 c l1
  have e : ∀ τ x, c.w878349 τ x → (1 / 2 : ℝ) • π (w040329 τ) = x := fun τ x o => by
    rw [o.2, w290572, ← map_smul (w258383 ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (v232593 c.v674267) := by
    obtain ⟨N, e, -⟩ := (w811016 g c.τ₀).2.1 _ (v620471 w285968 w737203)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.w373349]
    exact ch.conv.isPreconnected.image _ ch.w499379.continuousOn
  obtain ⟨x, o⟩ := w809214 c l1 w285968 w497427 w811016 h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (w040329 τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := v232593 c.v674267) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, w737203.1, e _ _ w737203⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := w809214 c l1 w285968 w497427 w811016 h
  exact (congrArg (· ∈ w715738 L) (e _ _ o)).mpr (w241452 l1 w285968 h₀ o)

variable {c}
theorem w309647 (p : w188430) (h₀ : J₀ ∈ w715738 L) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) : x ∈ v202846 L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  w785766 c (o.2.symm.trans h.2) ▸ d

end w174642.w990842
