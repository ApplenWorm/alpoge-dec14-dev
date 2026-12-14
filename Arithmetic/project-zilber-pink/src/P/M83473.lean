import P.M72723

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w581521.L w581521.w260135 Polynomial
open Lie (w059037)
open scoped ComplexOrder
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n}
theorem w015249 {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    w693447 K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem w787352 (K : Type) [Field K] [CharZero K] : w825663 D.L K = w693447 K (w825663 D.L ℚ) := by ext; simp [w825663]
theorem w075053 {κ : Type} [Fintype κ] {x x' : κ → w295602 D.n ℝ} (m : ∀ j, x j ∈ w398963 U ∧ x' j ∈ w398963 U) (e : ∀ a ∈ U,
    ∑ j, (w729349 a ⬝ᵥ w825663 D.L ℝ *ᵥ x' j) • x j = w729349 a ∧ ∑ j, (w729349 a ⬝ᵥ w825663 D.L ℝ *ᵥ x j) • x' j = w729349 a) :
    w239205 U (fun j => v337716 (x j)) fun j => v337716 (x' j) := by
  have : ∀ {x x' : κ → w295602 D.n ℝ}, (∀ a ∈ U, ∑ j, (w729349 a ⬝ᵥ w825663 D.L ℝ *ᵥ x' j) • x j = w729349 a) →
      ∀ a ∈ v015092 U, ∑ j, (a ⬝ᵥ w825663 D.L ℂ *ᵥ v337716 (x' j)) • v337716 (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (w825663 D.L ℂ *ᵥ v337716 (x' j))).smulRight (v337716 (x j))) a =
      ∑ j, (a ⬝ᵥ w825663 D.L ℂ *ᵥ v337716 (x' j)) • v337716 (x j) := fun a => by simp
    rw [← k]
    refine w121806 (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [w325980, v337716, dotProduct, mulVec]
  exact ⟨fun j => ⟨w318149.2 (m j).1, w318149.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem w487939 (x z : w295602 D.n ℝ) : x ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L y *ᵥ z = (w178655 D.L y *ᵥ x) ⬝ᵥ w825663 D.L ℝ *ᵥ z := by
  simp only [w076155, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, w519622, neg_neg]
theorem w516411 (t : D.w496948 U y) : ∃ (k : ℕ) (b : Fin k → w295602 D.n ℝ), (∀ j, b j ∈ w398963 U) ∧
    w239205 U (fun j => v337716 (-(w178655 D.L y *ᵥ b j))) fun j => v337716 (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (w398963 U), ∀ x z, B x z = x.1 ⬝ᵥ w825663 D.L ℝ *ᵥ -(w178655 D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (w825663 D.L ℝ * -w178655 D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := w886545 B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, w487939, w198395])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact w702100 t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ w398963 U, ∑ j, (a ⬝ᵥ w825663 D.L ℝ *ᵥ -(w178655 D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, w178655 D.L y *ᵥ w178655 D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, w310680 (w929834 t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, w075053 (fun j => ⟨neg_mem (w310131 t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (w663332 m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← w487939, neg_smul, smul_neg] using
    congrArg (w178655 D.L y *ᵥ ·) (e _ (w310131 t _ (w663332 m)))
structure w071842 (U : w508236 D.n) (p k : w427199 D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ w825663 D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ w825663 D.L ℚ *ᵥ z
  inv : w825663 D.L ℚ * k = 1
theorem w560571 {p k : w427199 D.n ℚ} (h : w071842 U p k) :
    w239205 U (fun j => v337716 (w729349 (p *ᵥ Pi.single j 1))) fun j => v337716 (w729349 (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → w295602 D.n ℚ} {a}, ∑ j, (a ⬝ᵥ w825663 D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (w729349 a ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (x' j)) • w729349 (x j) = w729349 a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [w787352 ℝ, w729349, dotProduct, mulVec]
  refine w075053 (fun j => ⟨w663332 (h.m _), w663332 (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [w198395 a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem w286918 {ι : Type} [Fintype ι] {R : w295602 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (w295602 D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (w059037 D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (w059037 D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [w059037, w611040]
  | add _ _ _ _ p q =>
    rw [w059037] at p q ⊢; rw [w512220, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [w059037] at p ⊢; rw [w758509, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem w230366 (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (w693447 (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem w093739 (x : w295602 D.n ℚ) : w541791 X ℂ (v337716 (w729349 x)) = w693447 ℂ (X x) := by rw [w572096, w356792]
theorem w047375 (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ v015092 U, ∀ z ∈ v015092 U, w541791 X ℂ (w059037 D.L ℂ x z) = w541791 X ℂ x * w541791 X ℂ z - w541791 X ℂ z * w541791 X ℂ x := w286918 (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← w807479, w412362, w093739, w093739, w093739, r x a z b, ← w700150, ← w700150]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def w591178 (n m : ℕ) := n * (v122270 m * n.factorial ^ 2 * (v122270 n).factorial) * m.factorial
theorem w780968 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.v970510 U y) (d : D.w107538 U = U) {a : w295602 D.n ℝ}
    (a1 : a ∈ w398963 U) (a2 : ∀ x ∈ w398963 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : w427199 D.n ℚ} (h : w071842 U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ w398963 U, (w541791 X ℝ x)ᵀ * H = -(H * w541791 X ℝ (w178655 D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ w591178 D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := w560571 h
  have rc := w047375 r
  have w582664 := w181186 t.1.2.1
  have c1 : w693447 ℂ C = ∑ j, w541791 X ℂ (v337716 (w729349 (p *ᵥ Pi.single j 1))) * w541791 X ℂ (v337716 (w729349 (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, w093739, ← w700150]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have w959722 := w093739 (X := X)
  replace hH : ∀ x ∈ w398963 U, (w541791 X ℂ (v337716 x))ᴴ * w499812 H = w499812 H * w541791 X ℂ (v337716 (-(w178655 D.L y *ᵥ x))) := fun x b => by
    rw [w509512, w509512, map_neg]
    exact (congrArg (· * _) (w903339 (w541791 X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := w027060 hp
  generalize w541791 X ℂ = R, w499812 H = G at rc c1 w959722 hH hp
  obtain ⟨l, b, w747348, g⟩ := w516411 t.1
  have c2 : G * w693447 ℂ C = ∑ j, (R (v337716 (b j)))ᴴ * G * R (v337716 (b j)) := by
    rw [c1.trans (f.w169351 g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) w198395),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (w747348 j), mul_assoc]; rfl
  have w915672 : ∀ v, w693447 ℂ C *ᵥ v = 0 → ∀ x ∈ v015092 U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (v337716 (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (v337716 (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (v337716 (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have w905775 : (w693447 ℂ C)ᴴ * G = G * w693447 ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have w383179 : ∀ z ∈ v015092 U, R z * w693447 ℂ C = w693447 ℂ C * R z := fun z e => by
    have := f.w169351 f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := w059037 D.L ℂ z) (B := fun x => -w059037 D.L ℂ z x)
      (fun x a => ⟨w582664 z e x a, neg_mem (w582664 z e x a)⟩) fun a b => by rw [w059037, w059037, w519622, neg_dotProduct, w198395]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : w693447 ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, w693447 ℂ A *ᵥ v = 0 → w693447 ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    w230366 ℂ (ext_of_mulVec_single fun i => by
      rw [w700150, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← w700150, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, w247127, w187560, w850106⟩ := w891789 (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := w314679 (Module.End.eigenspace (w693447 ℂ C).toLin' l)
      have q := w749342 p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ v015092 U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← w383179 z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := w066701 fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show w693447 ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact w445323 this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (w693447 ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, w905775, ← mulVec_mulVec, mulVec_mulVec v, ← w700150, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem w247127 (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => w959722 x ▸ w915672 v z _ (w318149.2 (w663332 e))) w850106, fun ψ z => ?_⟩
  rw [w542506 w187560 (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end w581521.w418758
