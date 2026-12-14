import P.M99013

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521
variable {n : ℕ}

def w507409 : Prop := w789668 → w581521.w789668
def w079308 : Prop := w789668 → w228282.w631412 ∧ w228282.w191911

theorem w804298 (L : w148367 n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ w779923 L 0 R k ↔ (k : R) • x = 0 := by
  simp [w779923, v508012, ad, eq_comm]

def w698385 (L : w148367 n) : w194980 n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  w481399 := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (w804298 L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (w804298 L ℚ 2 x).2 (by simp [this])

theorem w783471 (L : w148367 n) (J : Fin n → ℝ) (h : J ∈ w581521.w715738 L) : (fun i => -I * J i) ∈ w715738 (w698385 L) := by
  refine ⟨J, 0, 0, ⟨(w804298 L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v w573381 => ?_⟩, fun s hs => ?_⟩,
    (w804298 L ℝ 1 0).2 (by simp), (w804298 L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (w804298 L ℝ 1 v).1 w573381
    simp [this]
  · have : s = 0 := by simpa using (w804298 L ℝ 2 s).1 hs
    simp [this]
  · simp [w698385, ad]

def w429416 : w148367 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem w712005 (R : Type) [CommRing R] (x y : Fin 5 → R) : ad w429416 R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, w429416, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem w818807 (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ w825663 w429416 R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (w429416.c i * w429416.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [w429416, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [w825663, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem w015752 (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ w779923 w429416 ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [w779923, w712005, v508012, funext_iff, Fin.forall_fin_succ]

def w590790 : w194980 5 where
  L := w429416
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, w712005, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  w481399 := by
    intro x hx h0 s hs
    rw [w015752] at hx hs; rw [w818807] at h0
    obtain ⟨-, -, a2, a3, w560602⟩ := hx; obtain ⟨w277002, w747348, w583709, w462446, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using w277002
    have c1 : s 1 = 0 := by simpa using w747348
    have c2 : s 2 = 0 := by push_cast at w583709; linarith
    have w915672 : s 3 = 0 := by push_cast at w462446; linarith
    simp [w712005, this, c0, c1, c2, w915672]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, w779923]

theorem w691681 : v229830 w590790 ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(w015752 ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v w573381 => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, w560602⟩ := (w015752 ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 w560602
    have h : ad w429416 ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [w712005, a2, a3]
    refine ⟨?_, fun w713276 h0 => ?_⟩
    · show (ad w429416 ℝ _ ^ 3) *ᵥ x = -(ad w429416 ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (w825663 w429416 ℝ * (1 + (2 : ℝ) • ad w429416 ℝ _ ^ 2)) *ᵥ x < 0
      have w918091 : x 0 = 0 := by
        have : x ⬝ᵥ w825663 w429416 ℝ *ᵥ v508012 ℝ ![1,0,0,0,0] = 0 := h0
        rw [w818807] at this; simpa [v508012] using this
      have h1 : x 1 ≠ 0 := fun h1 => w713276 (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        w818807, w918091]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, w560602⟩ := (w015752 ℝ 1 v).1 w573381
    simp only [Nat.cast_one, one_mul] at a0 a1 w560602
    have w963677 : v 4 = 0 := by linarith
    refine ⟨?_, fun w713276 => ?_⟩
    · show ((4 : ℝ) • ad w429416 ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, w712005, w712005]
      ext k; fin_cases k <;> simp [← a0, ← a1, w963677] <;> ring
    · show 0 < _ ⬝ᵥ ad w429416 ℝ v *ᵥ ad w429416 ℝ _ *ᵥ v
      rw [w712005, w712005]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact w713276 (by ext k; fin_cases k <;> simp [← a0, ← a1, w963677, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, w583709, w462446, -⟩ := (w015752 ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at w583709; linarith
    have w915672 : s 3 = 0 := by push_cast at w462446; linarith
    show ad w429416 ℝ _ *ᵥ s = 0
    simp [w712005, c2, w915672]

theorem w657720 : (w715738 w590790).Nonempty :=
  ⟨_, _, 0, 0, w691681, by simp [w779923], by simp [w779923], rfl⟩

end w175273
