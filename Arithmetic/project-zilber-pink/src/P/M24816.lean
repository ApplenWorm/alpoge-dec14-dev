import P.M59918
import P.M76441
import P.M04895
import P.M73942

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.w782741
open Module Matrix w581521.L w581521.w234091 w581521.w234091.w566471

variable {n m : ℕ}
theorem w947256 {R : Type} [CommRing R] {φ : w892880 n m R} (h : Function.Injective φ.mulVec) {A B : w427199 m R} (e : φ * A = φ * B) :
    A = B := ext_iff_mulVec.2 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])

theorem w075682 {L : w148367 n} {L' : w148367 m} {φ : w892880 n m ℤ} (h : ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ) (R : Type)
    [CommRing R] (x : w295602 m R) :
    φ.map (Int.cast : ℤ → R) * ad L' R x = ad L R (φ.map Int.cast *ᵥ x) * φ.map (Int.cast : ℤ → R) := by
  have e : ∀ i, φ.map (Int.cast : ℤ → R) * w447472 L' R (Pi.single i 1) =
      w447472 L R (φ.map Int.cast *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → R) := fun i => by
    have := congrArg (·.map (Int.castRingHom R)) (h (Pi.single i 1))
    simp only [Matrix.map_mul, w747705.w600122] at this
    have s : Int.castRingHom R ∘ (Pi.single i 1 : w295602 m ℤ) = Pi.single i 1 := funext fun k => by simp [Pi.single_apply]
    rw [s, show Int.castRingHom R ∘ (φ *ᵥ Pi.single i 1) = φ.map Int.cast *ᵥ Pi.single i 1 from funext fun k => by simp] at this
    exact this
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, e]

theorem w502884 {D : w063846} {U : w508236 D.n} (h : D.Sub U) : ∃ (m : ℕ) (L : w148367 m) (φ : w892880 D.n m ℤ), Function.Injective φ.mulVec ∧
    (∀ x, φ * ad L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧ ∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := by
  let ι : w295602 D.n ℤ →ₗ[ℤ] w295602 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.n)) ((U.restrictScalars ℤ).comap ι)
  obtain ⟨φ, hφ⟩ : ∃ φ : w892880 D.n m ℤ, ∀ x, φ *ᵥ x = (b.equivFun.symm x).1 := ⟨Matrix.of fun i j => (b j).1 i, fun x =>
    funext fun i => by simp [mulVec, dotProduct, mul_comm]⟩
  have inj : Function.Injective φ.mulVec := fun x y e => b.equivFun.symm.injective (Subtype.ext (by rw [← hφ, e, hφ]))
  have la : ∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hφ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [e, hφ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la (ad D.L ℤ (φ *ᵥ Pi.single i 1) *ᵥ φ *ᵥ Pi.single j 1)).1
    ((congrArg (· ∈ U) (w747705.w608453 D.L (Int.castRingHom ℚ) _ _)).mp (h _ ((la _).2 ⟨_, rfl⟩) _ ((la _).2 ⟨_, rfl⟩)))
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin m → w427199 m ℤ, (∀ i k j, c i k j = w i j k) ∧
      ∀ i, φ * c i = ad D.L ℤ (φ *ᵥ Pi.single i 1) * φ := ⟨fun i => Matrix.of fun k j => w i j k, fun _ _ _ => rfl,
    fun i => Matrix.ext fun p j => (congrFun (hw i j) p).symm.trans (by rw [mulVec_mulVec, mulVec_single_one]; rfl)⟩
  have w942729 : ∀ x : w295602 m ℤ, φ * ∑ i, x i • c i = ad D.L ℤ (φ *ᵥ x) * φ := fun x => by
    rw [congrArg φ.mulVec (pi_eq_sum_univ' x)]
    simp only [w945512, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  refine ⟨m, ⟨c, fun i j k => ?_, fun i j => w947256 inj ?_⟩, φ, inj, w942729, la⟩
  · rw [c1, c1]
    exact congrFun (inj (show φ *ᵥ w i j = φ *ᵥ -w j i by rw [mulVec_neg, ← hw, ← hw, w605519])) k
  · simp only [c1]
    rw [w942729, ← hw, w343292, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc,
      Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]

theorem w749342 {Q A B : w427199 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

theorem w544209 {φ : w892880 n m ℤ} (h : Function.Injective φ.mulVec) : LinearMap.ker (w277309 φ).mulVecLin = ⊥ :=
  le_bot_iff.1 fun x (e : w277309 φ *ᵥ x = 0) => by
    obtain ⟨d, A, -, d0, a, -⟩ := w404253 x x
    obtain rfl : A = 0 := h (w143237 (by rw [w680328, a, mulVec_smul, e, smul_zero, mulVec_zero, w342578]))
    exact (v745273 d0).1 (a.symm.trans (w342578.trans (smul_zero _).symm))
theorem w287734 {α : w892880 n m ℚ} (h : LinearMap.ker α.mulVecLin = ⊥) : Function.Injective (w343542 α).mulVec :=
  (injective_iff_map_eq_zero (w343542 α).mulVecLin).2 fun x (e : w343542 α *ᵥ x = 0) =>
    w747705.w058938 (h ▸ (w034229 (U' := ⊥)).2 (e ▸ zero_mem _))
theorem w891840 (φ : w892880 n m ℤ) : w343542 (w277309 φ) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w352397 {U : w508236 n} {φ : w892880 n m ℤ} (h : ∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) : U = Submodule.map (w277309 φ).mulVecLin ⊤ := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨d, A, -, d0, a, -⟩ := w404253 x x
    obtain ⟨B, rfl⟩ := (h A).1 (a ▸ U.smul_mem _ hx)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← a, w680328]
    exact ⟨_, trivial, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨d, A, -, d0, a, -⟩ := w404253 x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← map_smul, ← a, mulVecLin_apply, ← w680328]
    exact (h _).2 ⟨A, rfl⟩

theorem w304827 (sp : w792789) {D : w063846} {U : w508236 D.n} {y x : w295602 D.n ℝ} (h : D.w496948 U y) (d : D.w107538 U = U) (a : x ∈ w398963 U)
    (b : x ∈ w398963 (D.w481399 U)) : x = 0 := by_contra fun ne => by
  have p := (v286093.w716345 h.1).dotProduct_mulVec_pos ne
  rw [star_trivial, v286093.w928618, w198395, show _ ⬝ᵥ _ = _ from ((sp D).2 y h.1).2.2 U d _ (v286093.w443828 h a) x b, neg_zero] at p
  exact p.false

theorem w852375 (w924829 : F.w311857) (sp : w792789) {D : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ} (h : D.w496948 U y) (d : D.w107538 U = U) :
    ∃ (D₁ : w063846) (φ : w892880 D.n D₁.n ℤ), Function.Injective φ.mulVec ∧ (∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧
      (∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0 := by
  obtain ⟨m, L, φ, inj, hom, la⟩ := w502884 h.2.1
  have ir := w287734 (w544209 inj)
  have w484899 : ∀ x, x ∈ w398963 U ↔ ∃ z, w343542 (w277309 φ) *ᵥ z = x := fun x => by
    rw [w352397 la, w211200]
    exact exists_congr fun z => and_iff_right w889875
  have hr := w075682 hom ℝ
  rw [w891840] at ir w484899
  obtain ⟨a, a1, a2⟩ := (w924829 D U y h).2.2.1
  obtain ⟨y₁, rfl⟩ := (w484899 a).1 a1
  have z : ad D.L ℝ (y - φ.map Int.cast *ᵥ y₁) * φ.map (Int.cast : ℤ → ℝ) = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, w605519, w796401.1 a2 _ ((w484899 _).2 ⟨v, rfl⟩), neg_zero, zero_mulVec]
  refine ⟨⟨m, L, y₁, ?_⟩, φ, inj, hom, la, z⟩
  generalize φ.map (Int.cast : ℤ → ℝ) = Φ at *
  have e : Φ * ad L ℝ y₁ = ad D.L ℝ y * Φ := by rwa [w550753, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have e' : ∀ A : w427199 m ℝ, Φ * (ad L ℝ y₁ * A) = ad D.L ℝ y * (Φ * A) := fun A => by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]
  have w144888 := (v286093.w409743 h.1).1
  have w368920 : Φ * w178655 L y₁ = w178655 D.L y * Φ := by
    rw [w178655, w178655, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', e, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨w947256 ir (by rw [pow_three, e', e', Matrix.mul_neg, e, ← Matrix.neg_mul, ← w144888, pow_three, Matrix.mul_assoc,
    Matrix.mul_assoc]), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, w804354, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, w003932, mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w891079, neg_pos]
    refine w749342 ((v286093.w716345 h.1).conjTranspose_mul_mul_same ir) ?_ fun e0 => x0 (ir ((w304827 sp h d ((w484899 _).2 ⟨x, rfl⟩)
      (w796401.2 fun w hw => ?_)).trans (mulVec_zero _).symm))
    · have t := w582246 w144888 (w178655 D.L y *ᵥ Φ *ᵥ x)
      rw [mulVec_mulVec _ (w178655 D.L y) (w178655 D.L y), w310680 w144888, one_mulVec] at t
      change _ = -(_ * ad L ℝ (w178655 L y₁ *ᵥ x))
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ Φ, hr, mulVec_mulVec, w368920, ← mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hr, transpose_mul, show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl,
        ← Matrix.mul_assoc, Matrix.mul_assoc Φᵀ, Matrix.mul_assoc Φᵀ (-_), neg_mul, mul_assoc (w825663 D.L ℝ), t, mul_neg,
        ← mul_assoc, w003932, neg_mul, mul_assoc (w825663 D.L ℝ), Matrix.mul_neg Φᵀ (-_), Matrix.neg_mul]
    · obtain ⟨v, rfl⟩ := (w484899 w).1 hw
      rw [w605519, mulVec_mulVec, ← hr, e0, Matrix.mul_zero, zero_mulVec, neg_zero]

end w581521.Top.w782741
