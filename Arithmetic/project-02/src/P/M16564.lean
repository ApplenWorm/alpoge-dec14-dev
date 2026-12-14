import P.M87690
import P.M50620
import P.M19377

namespace w595962

open Matrix Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem w258813 {A : Matrix κ κ ℝ} (hA : A.PosDef) (d : 1 ≤ A.det)
    {c : ℝ} (c₁ : 1 ≤ c)
    (h : (c • (1 : Matrix κ κ ℝ) - A).PosSemidef) {t : ℕ} (ht : Fintype.card κ ≤ t) :
      (c ^ t • A - 1).PosSemidef := by
  have up (i) : hA.1.eigenvalues i ≤ c := by
    have := h.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i)
    have n : (hA.1.eigenvectorBasis i : κ → ℝ) ⬝ᵥ hA.1.eigenvectorBasis i = 1 := by
      have := real_inner_self_eq_norm_sq (hA.1.eigenvectorBasis i)
      rwa [hA.1.eigenvectorBasis.norm_eq_one i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at this
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hA.1.mulVec_eigenvectorBasis, ← sub_smul,
      dotProduct_smul, n,
      smul_eq_mul, mul_one] at this
    linarith
  have low (i) : 1 ≤ c ^ t * hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues, ← prod_erase_mul _ _ (mem_univ i)] at d
    refine d.trans (mul_le_mul_of_nonneg_right ((prod_le_prod₀ (fun j _ =>
      (hA.eigenvalues_pos j).le)
      fun j _ => up j).trans ?_) (hA.eigenvalues_pos i).le)
    rw [prod_const]
    exact pow_le_pow_right₀ c₁ ((card_le_univ _).trans ht)
  have e : c ^ t • A - 1 = (hA.1.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (fun i =>
    c ^ t * hA.1.eigenvalues i - 1) *
      (hA.1.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (diagonal fun i =>
      c ^ t * hA.1.eigenvalues i - 1) = c ^ t • diagonal hA.1.eigenvalues - 1 by
      ext i j
      by_cases o : i = j <;> simp [o], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e]
  exact (PosSemidef.diagonal fun i => sub_nonneg.2 (low i)).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem w223412.v699857 {j : Matrix κ κ ℝ} {E E₁ : Matrix κ κ ℤ} {k H t : ℕ}
    (hE : w223412 j E k)
    (k₀ : k ≠ 0) (h₁ : (jᵀ * E₁.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (H • E - E₁).map ((↑) : ℤ →
      ℝ)).PosSemidef)
    (ht : Fintype.card κ ≤ t) :
      (jᵀ * ((k * (k * H + 1) ^ t) • E₁ - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨E', w745764⟩ := hE.exponent
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hE.positive.isStrictlyPositive
  have cast (a : ℕ) (X Y : Matrix κ κ ℤ) : jᵀ * (a • X - Y).map ((↑) : ℤ → ℝ) =
      (a : ℝ) • (jᵀ * X.map (↑)) - jᵀ * Y.map (↑) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_sub]
    congr 1
    ext
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp
  rw [cast] at h ⊢
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  have d : (k : ℝ) ^ Fintype.card κ * (jᵀ * E₁.map ((↑) : ℤ → ℝ)).det = (E' * E₁).det *
    (jᵀ * E.map ((↑) : ℤ → ℝ)).det := by
    have := congrArg (fun X => ((X.det : ℤ) : ℝ)) w745764
    simp only [det_mul, det_smul, det_one, Int.cast_mul, mul_one, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Int.cast_det] at this ⊢
    rw [← this]
    ring
  have d₁ : (1 : ℝ) ≤ (E' * E₁).det := by
    exact_mod_cast Int.cast_pos (R := ℝ).1 ((mul_pos_iff_of_pos_right hE.positive.det_pos).1
      (d ▸ mul_pos (pow_pos k₁ _) h₁.det_pos))
  have hP := hE.positive
  generalize jᵀ * E.map ((↑) : ℤ → ℝ) = P at h d e hP ⊢
  generalize jᵀ * E₁.map ((↑) : ℤ → ℝ) = Q at h d h₁ ⊢
  obtain ⟨U, rfl⟩ := hU
  have one : (U⁻¹).1ᴴ * P * (U⁻¹).1 = 1 := by
    rw [e, star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,
      Matrix.one_mul, Units.mul_inv]
  have back (X : Matrix κ κ ℝ) : U.1ᴴ * ((U⁻¹).1ᴴ * X * (U⁻¹).1) * U.1 = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.inv_mul,
      conjTranspose_one, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have A := (h₁.smul k₁).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  have key := w258813 A (c := (k * H + 1 : ℕ)) (t := t) (by
    have := congrArg det one
    rw [det_mul, det_mul, det_one] at this
    rw [det_mul, det_mul, det_smul, d]
    nlinarith) (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (by
    convert (((h.smul k₁.le).add hP.posSemidef).conjTranspose_mul_mul_same (U⁻¹).1) using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_smul, one_smul, one]
    abel) ht
  convert key.conjTranspose_mul_mul_same U.1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, back, e,
    star_eq_conjTranspose,
    smul_smul, Nat.cast_mul, Nat.cast_pow, mul_comm]

end w595962

section

open w403962.v724242 w403962.v050459
namespace w595962

open CategoryTheory in
theorem w807485.w206666 {K : w158202} {x : w965667} {A B : w440208 K}
    (h : w807485 x B) (i : w926949 A B) :
    w807485 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : w620177 A, (φ P).v036027 = P.v036027 ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, w874488.v663963 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [w874488.w859746 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (w874488.w859746 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.w361092 ≫ f.inv), (w874488.w859746 c f _ y).2 ?_⟩
    have : P.v036027 = ((P.w361092 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end w595962

end

section

open w403962.v724242 w403962.v050459
namespace w595962

open Matrix

section w962366
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ}
    {k k' : ℕ}

omit [DecidableEq κ] in
private theorem w273198 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem w223412.v576004 (h : w223412 j' E k) (unit : IsUnit a)
    (linear : v551114 j j' a) :
    w223412 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', w745764⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul,
      ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← w273198, ← w273198] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, w745764, mul_smul_comm, smul_mul_assoc, mul_one,
        left]

omit [DecidableEq κ] in
private theorem w403993.v576004 {r r' : Matrix κ κ w200342} {c : w200342}
    (h : w403993 r' c E E)
    (ha : w290905 r r' a a) : w403993 r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold w403993 w290905 at *
  rw [w273198, w273198, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by
      simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end w962366

open CategoryTheory

private theorem w558053 {K : w158202} {A B : w440208 K} {f : A.X ⟶ B.X}
    {φ : w620177 A →+ w620177 B}
    (h : ∀ P, (φ P).w361092 = P.w361092 ≫ f) : w633309 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by
    rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem w926949.w227578 {K : w158202} [NumberField K] {A B : w440208 K}
    (h : w926949 A B) {e : w687479 →+* ℂ} {g : ℕ}
    (F : w683817 A e g) (F' : w683817 B e g) : ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧
      v551114 F.complex F'.complex a ∧ ∀ s, w290905 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : w620177 B =>
    (Additive.ofMul (P.w361092 ≫ f.inv) : w620177 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : w620177 B =>
    (Additive.ofMul (P.w361092 ≫ f.inv) : w620177 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.w361092 ≫ f.inv) ≫ f.hom = P.w361092
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.w228207 F' (w558053 hφ)
  obtain ⟨b, -, hb⟩ :=
    F'.w228207 F (w558053 (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.w433431 F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [w273198, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.w433431 F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (w683817.w951574 h₁ h₂ 1).2 fun _ _ => rfl
  rw [w290905, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (w200342.v439727 one), la, fun s =>
    (w683817.w951574 ha ha s).2 fun N m =>
      Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change w376987 _ (w001536 s) ≫ (φ _).w361092 =
    (w376987 _ (w001536 s) ≫ w511088.w361092 _) ≫ f.hom
  rw [hφ, Category.assoc]

theorem w615911 : Computable w986127 := by
  have h := w757602
  have f : Computable fun t : ℕ => t.factorial := w470174.w910520 .id
  exact w470174.w760388 h (w470174.w912365 f
    (w470174.w366488 (w470174.w760388
    (w470174.w912365 f h) (.const 1)) .id))

private theorem w235790 {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef)
      (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem w926949.w755145 {K : w158202} [NumberField K] {A B : w440208 K}
    (iso : w926949 A B) {e : w687479 →+* ℂ}
    {g t : ℕ} (F : w683817 A e g) (F' : w683817 B e g) {χ : w115993 K →* w200342}
    {E E' : Matrix (v589840 g) (v589840 g) ℤ} (ht : 2 * g ≤ t) (dual : w071226 F.complex t.factorial)
    (hE : w223412 F.complex E t.factorial) (w745764 : w223412 F'.complex E' t.factorial)
    (inv : ∀ s, w403993 (F.law s) (χ s) E E) (inv' : ∀ s,
      w403993 (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧ v551114 F.complex F'.complex a ∧
      (∀ s, w290905 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (w986127 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (w986127 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, w032096⟩ := iso.w227578 F F'
  have card : Fintype.card (v589840 g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', w573261, w144888, small⟩ :=
    w737708 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (w745764.v576004 unit la) inv (fun s => (inv' s).v576004 (w032096 s)) fun s a ha =>
      (w842965 K A A e g F F a ha).1 s
  have linear : v551114 F.complex F'.complex (a * u) := by
    unfold v551114 at *
    rw [w273198, mul_assoc, w573261, ← mul_assoc, la, mul_assoc]
  have pos := (w745764.v576004 (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by
    simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, w235790 hE.positive small le_self_add,
    w235790 pos (hE.v699857 t.factorial_ne_zero pos small card) le_add_self⟩
  rw [w290905, w273198, ← mul_assoc, w032096 s, mul_assoc, w144888 s, mul_assoc]

end w595962

end

section

namespace w595962

variable {β D S : ℕ → ℕ}

theorem w534076 (h : ∀ n, w418149 (β n) n fun F => w071226 F.complex (D n).factorial) :
    w350811 β fun n k => w986127 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE w745764 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial :=
    Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.w755145 F F' (le_add_left (Nat.mul_le_mul_left 2 hg))
    ((h n K A e g F hb hg hK good).v873494
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.v873494 d) (w745764.v873494 d) inv inv'

namespace v531393

theorem w710885 (s : ∀ n, w179268 (β n) n (S n)) :
    w350811 β fun n k => w825686 (β n) (S n) k :=
  w534076 (D := fun n => w194263 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).w413977 le_rfl K A e g F hb hg hK good).1

end v531393

end w595962

end
