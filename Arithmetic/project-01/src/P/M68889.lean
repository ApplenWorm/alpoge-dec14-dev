import P.M33288
import P.M67127
import P.M30911
import P.M18848

namespace w595962

open Matrix w807688

section w962366
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem w357599 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem w223412.v576004 (h : w223412 j' E k) (unit : IsUnit a) (linear : v551114 j j' a) :
    w223412 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', w745764⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← w357599, ← w357599] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, w745764, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem w403993.v576004 {r r' : Matrix κ κ w200342} {c : w200342} (h : w403993 r' c E E)
    (ha : w290905 r r' a a) : w403993 r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold w403993 w290905 at *
  rw [w357599, w357599, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end w962366

open CategoryTheory

private theorem w558053 {K : w870640} {A B : w589644 K} {f : A.X ⟶ B.X} {φ : w207321 A →+ w207321 B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : w633309 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem w926949.w227578 {K : w870640} [NumberField K] {A B : w589644 K} (h : w926949 A B) {e : w340002 →+* ℂ} {g : ℕ}
    (F : w683817 A e g) (F' : w683817 B e g) : ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧
      v551114 F.complex F'.complex a ∧ ∀ s, w290905 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : w207321 B => (Additive.ofMul (P.hom ≫ f.inv) : w207321 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : w207321 B => (Additive.ofMul (P.hom ≫ f.inv) : w207321 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.w228207 F' (w558053 hφ)
  obtain ⟨b, -, hb⟩ := F'.w228207 F (w558053 (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.w433431 F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [w357599, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.w433431 F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (w683817.w951574 h₁ h₂ 1).2 fun _ _ => rfl
  rw [w290905, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (w200342.v439727 one), la, fun s =>
    (w683817.w951574 ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change w985940 _ (w815726 s) ≫ (φ _).hom = (w985940 _ (w815726 s) ≫ w300491.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def w986127 (t : ℕ) : ℕ := w201555 t + t.factorial * (t.factorial * w201555 t + 1) ^ t

theorem w615911 : Computable w986127 := by
  have h := w757602
  have f : Computable fun t : ℕ => t.factorial := w823596.w686899.v038148 .id
  exact w823596.w686899.add h (w823596.w686899.mul f (w823596.w686899.pow (w823596.w686899.add (w823596.w686899.mul f h) (.const 1)) .id))

private theorem w235790 {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem w926949.w755145 {K : w870640} [NumberField K] {A B : w589644 K} (iso : w926949 A B) {e : w340002 →+* ℂ}
    {g t : ℕ} (F : w683817 A e g) (F' : w683817 B e g) {χ : v419327 K →* w200342}
    {E E' : Matrix (v589840 g) (v589840 g) ℤ} (ht : 2 * g ≤ t) (dual : w071226 F.complex t.factorial)
    (hE : w223412 F.complex E t.factorial) (w745764 : w223412 F'.complex E' t.factorial)
    (inv : ∀ s, w403993 (F.law s) (χ s) E E) (inv' : ∀ s, w403993 (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧ v551114 F.complex F'.complex a ∧
      (∀ s, w290905 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (w986127 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (w986127 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, w032096⟩ := iso.w227578 F F'
  have card : Fintype.card (v589840 g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', w573261, w144888, small⟩ := w737708 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (w745764.v576004 unit la) inv (fun s => (inv' s).v576004 (w032096 s)) fun s a ha => (w842965 K A A e g F F a ha).1 s
  have linear : v551114 F.complex F'.complex (a * u) := by
    unfold v551114 at *
    rw [w357599, mul_assoc, w573261, ← mul_assoc, la, mul_assoc]
  have pos := (w745764.v576004 (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, w235790 hE.positive small le_self_add,
    w235790 pos (hE.v699857 t.factorial_ne_zero pos small card) le_add_self⟩
  rw [w290905, w357599, ← mul_assoc, w032096 s, mul_assoc, w144888 s, mul_assoc]

theorem w971533 {β : ℕ → ℕ} (hβ : Computable β) (b : w714951 β) : w285235 β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => w986127 (H n + k + 2 * β n), w615911.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE w745764 inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.w755145 F F' (by omega) ((b n K A e g F hb hg hK good).1.v873494
    (Nat.factorial_dvd_factorial (by omega))) (hE.v873494 d) (w745764.v873494 d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end w595962
