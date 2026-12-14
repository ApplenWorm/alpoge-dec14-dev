import Mathlib.Data.Rat.Star
import P.M73443

open Module Matrix
noncomputable section
namespace w403962.w732699.w418408.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def w856252 (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem w448567 {a : w882018 (Fin g)} :
    a ∈ w429632 (Fin g) ↔ w856252 a.1 ∧ w856252 a.2 := by
  rw [w184472]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v w573381 using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext w573381)⟩

theorem w891341 (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : w856252 x) :
    w856252 (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem w963502 {x y : Fin g → ℚ} (h : w856252 x) (h' : w856252 y) :
    w856252 (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem w828451 {x y : Fin g → ℚ} (h : w856252 x) (h' : w856252 y) :
    w856252 (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem w357599 {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem w886192 {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ}
    (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← w357599, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem w795785 {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g →
    ℚ} :
    w856252 x ↔ w856252 (A.map Int.cast *ᵥ x) := by
  refine ⟨w891341 A, fun k => ?_⟩
  have := w891341 B k
  rwa [mulVec_mulVec, w886192 h, one_mulVec] at this

theorem w127363 (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    w903786 (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ
      w903786 fun i => x i := by
  funext i; simp [w903786, mulVec, dotProduct]

theorem w632445 (s : w021954 Ω) {U W : Matrix (Fin g) (Fin g) ℤ}
    (h : W * U = 1) :
    w021954 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, w886192 h, one_mulVec] using this

theorem w736307 {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    w798998 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = w798998 Ω
      z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold w798998
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    w244397 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem w194851 {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1)
    (h' : U * W = 1)
    (a : w882018 (Fin g)) : w498431 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (w940000 a) =
      w498431 Ω (w940000 (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : w635763 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (w940000 a) =
    (U.map Int.cast)ᵀ *ᵥ
      w635763 Ω (w940000 (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [w635763, w940000, w127363]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      w886192 h2, one_mulVec]
  unfold w498431
  rw [k, w736307 h h', dotProduct_mulVec, vecMul_transpose]
  simp only [w940000, w127363]

theorem w495665 (d : 2 ∣ r) (z : r ≠ 0) (s : w021954 Ω)
    {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    w021954 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, w988629 M ∧ w271768 r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M
        (w271768 r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨w632445 s h, ?_⟩
  obtain ⟨M, m, k⟩ := w665321 d z (fun a : w882018 (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [w448567, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul,
        ← w795785 h, ← w795785 h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, w632445 s h, one_ne_zero, fun a => by
      simp [w194851 h h', w922061]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by
    simp [w194851 h h', w922061]).trans (one_smul _ _)⟩

theorem w249637 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, ite_eq_right q, ite_eq_right (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact ite_eq_left (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (ite_eq_right (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem w892359 (s : w021954 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    w021954 (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem w136792 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    w798998 (Ω + B.map Int.cast) z = w798998 Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold w798998
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := w249637 b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (w244397 (_ + (_ + _))), ← w487193 k, ← w928827]
  congr 1
  ring

theorem w286858 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (a : w882018 (Fin g)) :
    w498431 (Ω + B.map Int.cast) (w940000 a) = w244397 ((-(a.1 ⬝ᵥ fun i =>
      (B i i : ℚ) / 2) : ℚ) : ℂ) *
      w498431 Ω (w940000 (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : w635763 Ω (w940000 (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i =>
    (B i i : ℚ) / 2)) =
      w635763 (Ω + B.map Int.cast) (w940000 a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [w635763, w940000, w903786, mulVec, dotProduct, add_mul,
      Finset.sum_add_distrib, add_assoc]
  unfold w498431
  rw [k, w136792 b, ← mul_assoc, ← w928827, dotProduct_add]
  congr 2
  simp [w940000, w903786, dotProduct]

theorem w655607 (d : 2 ∣ r) (z : r ≠ 0) (s : w021954 Ω)
    {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    w021954 (Ω + B.map Int.cast) ∧ ∃ M, w988629 M ∧
      w271768 r (Ω + B.map Int.cast) = M (w271768 r Ω) := by
  refine ⟨w892359 s b, ?_⟩
  obtain ⟨M, m, k⟩ := w665321 d z (fun a : w882018 (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [w448567, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := w891341 B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨w963502 h', fun k => by simpa using w828451 k h'⟩)
    (w448567.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (w448567.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, w892359 s b, one_ne_zero, fun a => by
      rw [w286858 b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [w286858 b, one_mul]).trans (one_smul _ _)⟩

theorem w267602 (d : 2 ∣ r) (z : r ≠ 0) (s : w021954 Ω)
    (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), w021954 Ω' ∧ w988629 M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ w271768 r Ω' = c • M (w271768 r Ω) := by
  have e : ∀ a : w882018 (Fin g), w940000 (Function.update a.1 i (a.2 i),
    Function.update a.2 i (-a.1 i)) =
      (Function.update (w940000 a).1 i ((w940000 a).2 i),
        Function.update (w940000 a).2 i (-(w940000 a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [w940000, q]
  obtain ⟨M, m, k⟩ := w665321 d z (fun a : w882018 (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [w448567, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (w448567.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := w659392 s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, w922061]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := w659392 s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, w922061]⟩

end w403962.w732699.w418408.Cone

end
