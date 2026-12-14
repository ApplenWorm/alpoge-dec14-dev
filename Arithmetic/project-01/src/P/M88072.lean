import P.M98206
import P.M05632
import P.M58490
import P.M56563
import P.M20490

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def w036938 (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem w340113 {a : w811617 (Fin g)} : a ∈ w829584 (Fin g) ↔ w036938 a.1 ∧ w036938 a.2 := by
  rw [w448538]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v w573381 using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext w573381)⟩

theorem w403986 (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : w036938 x) :
    w036938 (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem w973794 {x y : Fin g → ℚ} (h : w036938 x) (h' : w036938 y) : w036938 (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem w445900 {x y : Fin g → ℚ} (h : w036938 x) (h' : w036938 y) : w036938 (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem w051245 {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem v327271 {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← w051245, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem v050325 {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g → ℚ} :
    w036938 x ↔ w036938 (A.map Int.cast *ᵥ x) := by
  refine ⟨w403986 A, fun k => ?_⟩
  have := w403986 B k
  rwa [mulVec_mulVec, v327271 h, one_mulVec] at this

theorem w889171 (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    w040329 (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ w040329 fun i => x i := by
  funext i; simp [w040329, mulVec, dotProduct]

theorem w386801 (s : w421579 Ω) {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) :
    w421579 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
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
    simpa only [mulVec_mulVec, v327271 h, one_mulVec] using this

theorem w443218 {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    v384309 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = v384309 Ω z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold w242173.K.v384309
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem w336893 {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (a : w811617 (Fin g)) : w385834 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (v382633 a) =
      w385834 Ω (v382633 (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : w443008 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (v382633 a) = (U.map Int.cast)ᵀ *ᵥ
      w443008 Ω (v382633 (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [w443008, v382633, w889171]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      v327271 h2, one_mulVec]
  unfold w385834
  rw [k, w443218 h h', dotProduct_mulVec, vecMul_transpose]
  simp only [v382633, w889171]

theorem w720505 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    w421579 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, w463224 M ∧ w733006 r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M (w733006 r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨w386801 s h, ?_⟩
  obtain ⟨M, m, k⟩ := w506658 d z (fun a : w811617 (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [w340113, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul, ← v050325 h, ← v050325 h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, w386801 s h, one_ne_zero, fun a => by
      simp [w336893 h h', w340790]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by simp [w336893 h h', w340790]).trans (one_smul _ _)⟩

theorem w150517 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, if_neg q, if_neg (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact if_pos (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (if_neg (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem w359411 (s : w421579 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    w421579 (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem w833917 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    v384309 (Ω + B.map Int.cast) z = v384309 Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold w242173.K.v384309
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := w150517 b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (ex (_ + (_ + _))), ← w347996 k, ← w340837]
  congr 1
  ring

theorem w933179 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (a : w811617 (Fin g)) :
    w385834 (Ω + B.map Int.cast) (v382633 a) = ex ((-(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2) : ℚ) : ℂ) *
      w385834 Ω (v382633 (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : w443008 Ω (v382633 (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) =
      w443008 (Ω + B.map Int.cast) (v382633 a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [w443008, v382633, w040329, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_assoc]
  unfold w385834
  rw [k, w833917 b, ← mul_assoc, ← w340837, dotProduct_add]
  congr 2
  simp [v382633, w040329, dotProduct]

theorem w476725 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    w421579 (Ω + B.map Int.cast) ∧ ∃ M, w463224 M ∧ w733006 r (Ω + B.map Int.cast) = M (w733006 r Ω) := by
  refine ⟨w359411 s b, ?_⟩
  obtain ⟨M, m, k⟩ := w506658 d z (fun a : w811617 (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [w340113, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := w403986 B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨w973794 h', fun k => by simpa using w445900 k h'⟩)
    (w340113.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (w340113.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, w359411 s b, one_ne_zero, fun a => by rw [w933179 b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [w933179 b, one_mul]).trans (one_smul _ _)⟩

theorem w764554 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), w421579 Ω' ∧ w463224 M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ w733006 r Ω' = c • M (w733006 r Ω) := by
  have e : ∀ a : w811617 (Fin g), v382633 (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i)) =
      (Function.update (v382633 a).1 i ((v382633 a).2 i), Function.update (v382633 a).2 i (-(v382633 a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [v382633, q]
  obtain ⟨M, m, k⟩ := w506658 d z (fun a : w811617 (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [w340113, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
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
    (w340113.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := w109391 s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, w340790]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := w109391 s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, w340790]⟩

end w357067.K.w196953

end
