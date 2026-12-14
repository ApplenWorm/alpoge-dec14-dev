import P.M83305
import P.M56094
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w851439 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, Matrix.one_apply]
theorem w863697 : w378386 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, w851439⟩
theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w011361 {A : v460876 g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def w488775 (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem w488775.mul [Fintype m] {A : Matrix k m ℚ} (h : w488775 X A) (h' : w488775 Y B) : w488775 (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem w615366 (h0 : 0 < D) (h : w378386 X ((D : ℚ) • A)) : w488775 X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := w556393.w534772.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem w465222 (h : w378386 X ((D : ℚ) • A)) (h' : w488775 Y A) : w378386 (D * Y) ((D : ℚ) • A) := w556393.w534772.2 fun i j => by
  obtain ⟨z, -, h2⟩ := w556393.w534772.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem w478365 {D : ℕ} {α : v460876 g ℚ} (h : w962158 D α) (A B : v460876 g ℤ) : w962158 D (v886128 A * α * v886128 B) :=
  let ⟨h0, Z, w512847⟩ := h
  ⟨h0, A * Z * B, (w231131 _ _).trans (by rw [w231131, show v886128 Z = _ from w512847, mul_smul_comm, smul_mul_assoc])⟩
theorem w545080 : v886128 (1 : v460876 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w900305 (fr : w645496.Frame) (g : ℕ) : ∃ f, w556393.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, w962158 D α →
    ∃ γ : w467740 g, w488775 (f D) (v886128 γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.w440415 g
  obtain ⟨c, hc, w886459⟩ := fr.w224482 g c₀ c0
  refine ⟨_, (w556393.Poly.const (Fintype.card (w613553 g))).mul (((w556393.Poly.const (Fintype.card (w613553 g))).mul ((w556393.Poly.const 1).mul
    (w556393.Poly.v011996.mul (w556393.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : w300491 g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : w300491 g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : w300491 g) ∈ w499241 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := w478365 hD γ.1 1
  rw [w545080, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize v886128 γ.1 * α = A at *
  obtain ⟨w109557, W, hW⟩ := w478365 s2 (J _ ℤ) (J _ ℤ)
  rw [w851439] at hW
  have tm : ∀ A B : v460876 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have w694113 : w814766 (w913766 A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [w814766, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show w040329 (I • 1 : w300491 g) = J _ ℝ by simp [w040329, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact w642562.G.w911321), w011361 s1,
      ← show toR (J _ ℚ) = J _ ℝ from w642562.G.w796599 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, w247127, w187560, -⟩, -⟩ := w886459 _ hγ
  have w850106 := fun x => ((fr.w831488 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [w694113] at w187560 w850106
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have w555825 := w615366 (D := 1) one_pos (by simpa using w863697 (g := g))
  refine (w555825.mul fun x y => ?_).mul w555825
  have D1 : (0 : ℝ) < D := by exact_mod_cast w109557
  have w033666 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have w747348 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have w574061 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [w033666, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (w850106 x)
    rw [w574061] at this ⊢
    exact_mod_cast this
  have w583709 := fun x => (le_mul_of_one_le_right hc.le (w747348 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w187560 x x)) (sq_nonneg _)))
  have w462446 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w187560 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (w247127 (.inr i))).2 (w583709 (.inr i))
    · exact (le_mul_inv_iff₀ (w247127 (.inr i))).1 (w583709 (.inl i))
  have w810668 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← w033666] at w810668
  have w623347 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left w810668 (sq_nonneg c)]) D1.le).2
  have w355749 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 w623347).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast w355749

theorem w635999 {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem w116912 : w752838 := by
  rintro ⟨fr, -, -, ⟨m1, w066881, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := w900305 fr g
  obtain ⟨e, he⟩ := w556393.Poly.v011996.mul ((hf.add (.const 1)).add (((w556393.Poly.const (Fintype.card (w613553 g))).mul
    ((w556393.Poly.const (Fintype.card (w613553 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((w066881 g r).1 ℚ).1 α).1 hα
  obtain ⟨w109557, X, x1, w838305⟩ := w269282.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (w269282.2 ⟨w109557, X, x1, ((w204487 x1).1 w838305).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : w228282.w772616 g r ℤ, w488775 1 (b'.map Int.cast + v886128 γ₀.1 * b) :=
    ⟨of fun i j => -round ((v886128 γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (w066881 g r).2.2.2 γ₀ b' _ ((hc.add ((w556393.w573579 (m1 := m1) (v := b'.map Int.cast)
    (v' := v886128 γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, w253539, y⟩ := w269282.1 (w478365 hD γ.1 1)
  rw [w545080, mul_one] at y
  rw [h3, (((w066881 g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨w223984, y2, w501625, w822701⟩ := (w204487 w253539).1 y
  have w555825 := w488775.mul (A := _ᵀ) (fun i j => h2 j i) (w615366 (D := 1) one_pos (by simpa using w863697 (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine w783424.2 ⟨D, w109557, d1, (w204487 d1).2 ⟨(w465222 w223984 h1).mono (le _ (by omega)), (w465222 y2 h2).mono (le _ (by omega)),
    (w465222 w501625 fun i j => (abs_neg _).trans_le (w555825.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (w465222 w822701 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact w635999 (h4 i j) (w555825.mul h2 i j)

theorem w399674 (w258653 : w781981) {T T' : w300491 (g + r)} (h : T ∈ w982834 g r) (h' : T' ∈ w982834 g r) (e : w779923 T = w779923 T') : T = T' := by
  have om : ∀ T T' : w300491 (g + r), w805591 T * w073643 T' = T' - T := fun T T' => by
    rw [w805591, w073643, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : w805591 T * w676138 T * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = -I • (w805591 T * w676138 T) := by
    rw [w676138, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : w805591 T * w779923 T = -I • w805591 T := by
    rw [w779923, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (w258653 g r _ h).1.isUnit]
  have w694113 : w779923 T' * w073643 T' = I • w073643 T' := (((w258653 g r _ h').2.1 _).2 rfl).1
  have w033666 := Matrix.mul_assoc (w805591 T) (w779923 T) (w073643 T')
  rw [e2, e, w694113, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at w033666
  exact (sub_eq_zero.1 (w033666.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem w069672 {R : Type} [CommRing R] (A B C D : v460876 (g + r) R) : w496204 A B * w496204 C D = w496204 (A * C) (B * D) := by
  simp only [w496204, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem w159268 {R : Type} [CommRing R] : w496204 (1 : v460876 (g + r) R) (1 : v460876 (g + r) R) = 1 := by
  simp only [w496204, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem w133841 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : v460876 (g + r) R) :
    (w496204 A B).map φ = w496204 (A.map φ) (B.map φ) := by
  rw [w266914, w266914, Matrix.map_add _ (map_add φ), w383175, w383175]
theorem w349611 {α α' : v460876 (g + r) ℚ} (h : v879467 α) (h' : v879467 α') : v879467 (w496204 α α') := by
  have q : ∀ {g r : ℕ} {A : v460876 (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * w642562.G.v385319 g r ℚ = w642562.G.v385319 g r ℚ := by
    intro g r A; simpa using w642562.G.w329511 (A := A) (c := 1)
  have w513829 : J (Fin ((g + g) + (r + r))) ℚ = w496204 (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← w159268, w266914, w266914, mul_add, w884026 (w241379 _), w884026 (w241379 _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [w513829, show (w496204 α α')ᵀ = w496204 αᵀ α'ᵀ by rw [w266914, w266914, transpose_add, w065356, w065356], w069672, w069672,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (w642562.G.v385319 _ _ ℚ), ← w159268]
    simp only [w266914, add_mul, w554895 (w082773 _), q.1 h.2, q.1 h'.2, one_mul]
theorem w696296 {α β : v460876 (g + r) ℚ} (h : v879467 α) (h' : v879467 β) : v879467 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem w929937 : w964211 := by
  rintro ⟨fr, -, -, ⟨m1, w066881, w894543, w258653, -, w399601, -⟩, -⟩ w021248 w581550 g r
  obtain ⟨c, w581550⟩ := w581550 (g + g) (r + r)
  have k := w556393.Poly.const (Fintype.card (w613553 ((g + g) + (r + r))))
  have p := (w556393.Poly.v011996.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .v011996)).mul (k.mul ((k.mul ((w556393.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨w109557, Z, w512847⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, w570428, ⟨δ, hδ, w074350⟩, w809400⟩ => ?_⟩
  have hμ := w349611 h h'
  have w429748 := w556393.w315547 hμ
  have w259060 : ∀ {A : v460876 (g + r) ℚ}, v879467 A → w228282.toC A * (w228282.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (w556393.w315547 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r, w913766 (w496204 α α') (w228578 T T') = w228578 (w913766 α T) (w913766 α' T') :=
    fun T a T' a' => by
      obtain ⟨w747348, w583709, -⟩ := (w258653 g r T a).2.2.2 α h
      obtain ⟨w462446, w810668, -⟩ := (w258653 g r T' a').2.2.2 α' h'
      have c1 := ((w021248 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((w021248 g r g r).1 _ _).1.2 ⟨w747348, w462446⟩
      obtain ⟨w623347, w355749, -⟩ := (w258653 _ _ _ c1).2.2.2 _ hμ
      refine w399674 w258653 w623347 c2 ?_
      rw [w355749, ((w021248 g r g r).1 _ _).2.2 c1, ((w021248 g r g r).1 _ _).2.2 c2, w583709, w810668,
        show w228282.toC (w496204 α α') = w496204 (w228282.toC α) (w228282.toC α') from w133841 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := w496204 (w228282.toC α)⁻¹ (w228282.toC α')⁻¹) (by rw [w069672, w259060 h, w259060 h', w159268]), w069672, w069672]
  obtain ⟨hT, hT'⟩ := ((w021248 g r g r).1 _ _).1.1 w570428.1
  obtain ⟨w271382, w391106⟩ := w556393.w922011 w429748 𝔮
  have w807418 : w962158 D (w496204 α α') := ⟨w109557, w496204 Z Z', (w133841 (Int.castRingHom ℚ) _ _).trans (by
    erw [w512847, hZ']; rw [w266914, w266914, w642625, w642625, smul_add])⟩
  have hν := w696296 hμ ((w066881 _ _).2.2.1 _ (w642562.G.w208700 hδ)).1
  obtain ⟨γ, hγ, w942729⟩ := w581550 _ D hν (by simpa only [w545080, one_mul] using w478365 w807418 1 δ⁻¹.1)
  obtain ⟨E, w465394, -, ib⟩ := w783424.1 (w942729.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨w271382, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((w399601 _ _ _ hμ).2.2.2 _ _ w391106).2.2 _ w570428.1).2.1 w570428,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← w556393.w938256 w429748 A] at hA ⊢
    show w556393.w659328 (w496204 α α') ((w496204 α α')⁻¹ * A * w496204 α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (w074350 ((w391106 _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show w496204 α α' * A * (w496204 α α')⁻¹ ∈ Submodule.span ℚ _
    have w926895 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w465394.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero w926895 w926895)).1 (Submodule.subset_span ⟨w271382.smul_mem _ ((w391106 A).1 a1), ?_⟩)
    obtain ⟨B', w747348, w583709⟩ := ((ib.mul (w556393.w378386.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((w863697.mul ib.v159054).mul w863697).v480196).mono (he (D + N))
    refine ⟨B', w747348, w583709.trans ?_⟩
    have w816496 := w556393.w315547 ((w066881 _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← w011361 (w696296 ((w066881 _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, w556393.w973586, w556393.w973586, inv_inv,
      ← w556393.w973586 δ]
    show _ = _ * ((E * E : ℚ) • (w496204 α α' * A * (w496204 α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ w816496]
  · rw [← (((w399601 _ _ _ h).2.2.2 _ _ ((w399601 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨w747348, -, w583709⟩ := (w258653 g r T₁ h1).2.2.2 _ (w399601 _ _ _ h').1
    have w462446 := w583709 _ h'
    rw [mul_nonsing_inv _ (w556393.w315547 h'), ((fr.hL2 _).2.2.1 _).1] at w462446
    rw [w462446, ← (((w399601 _ _ _ h').2.2.2 _ _ ((w399601 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, w809400 T₀ h0 _ w747348 ?_, rfl⟩
    have w810668 := (((w399601 _ _ _ (w399601 _ _ _ hμ).1).2.2.2 _ _ (w556393.w066414 w429748 w391106)).2.2 _ ad.1).2.1 ad
    rwa [w462446, ← act _ h0.1 _ w747348, ← ((w258653 _ _ _ (((w021248 g r g r).1 _ _).1.2 ⟨h0.1, w747348⟩)).2.2.2 _ hμ).2.2 _ (w399601 _ _ _ hμ).1,
      nonsing_inv_mul _ w429748, ((fr.hL2 _).2.2.1 _).1] at w810668

end w228282.w580425
