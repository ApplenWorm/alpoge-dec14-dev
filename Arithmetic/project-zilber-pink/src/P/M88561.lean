import P.M09191

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix w581521 w581521.L
open w810138 (w613553 v460876 w238469)
open w228282 (v602622 w601501 w772616 w599178 w819929)
variable {n g r : ℕ} {D : w194980 n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def v071449 (χ : w295602 n ℚ) : w427199 n R := -((w047994 D R)ᵀ * (of fun a => v508012 R χ ᵥ* (D.L.c a).map Int.cast) * w047994 D R)
theorem w400984 (χ : w295602 n ℚ) : w246276 R (v071449 D ℚ χ) = v071449 D R χ := by
  rw [v071449, v071449, ← w250084 (R := R)]; ext; simp [w246276, mul_apply, vecMul, dotProduct, v508012]
theorem w359377 (χ : w295602 n ℚ) (u v : w295602 n R) : u ⬝ᵥ v071449 D R χ *ᵥ v = -(v508012 R χ ⬝ᵥ ad D.L R (w047994 D R *ᵥ u) *ᵥ w047994 D R *ᵥ v) := by
  rw [v071449, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem w551462 (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem w644049 (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (w551462 f) i) j
theorem w728194 (f : R →+* R') (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) :
    (v602622 c a v S).map f = v602622 (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (w228282.w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w228282.w694113 g r).surjective j <;>
    simp [v602622, w228282.w683382, w644049, mul_apply, one_apply, apply_ite f]
theorem w448506 (f : R →+* R') (p q : w772616 g r R) : (w601501 p q).map f = w601501 (p.map f) (q.map f) := by
  ext; simp [w601501, w644049, mul_apply]
theorem w172778 (x : w295602 n R) : w731930 D R (v132881 D R *ᵥ x) = w731930 D R x := by
  conv_rhs => rw [← v989340 (D := D) x, w731930, add_dotProduct, add_dotProduct, ← w731930, ← w731930, ← w731930, w334558 (v881710 x), w334558 (w066881 x), add_zero, add_zero]

structure w886607 (D : w194980 n) (g r : ℕ) where
  χ : Fin r → w295602 n ℚ
  E : Fin r → Matrix (w613553 g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (w613553 g) ℚ
  one : ∑ j, E j * F j = 1
  w621253 : ∀ i j, F i * E j = if i = j then w047994 D ℚ else 0
  w357546 : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then v071449 D ℚ (χ j) else 0
theorem w890289 {J₀ : w295602 n ℝ} (h : v229830 D J₀) (χ : Fin r → w295602 n ℚ) (p : ∀ j, w704041 D J₀ (v508012 ℝ (χ j))) :
    ∃ g, ∃ k : w886607 D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → w295602 n ℚ) →ₗ[ℚ] (Fin r → w295602 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ v071449 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (v071449 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (w047994 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, v881710]
  obtain ⟨g, b, w747348, w583709, w462446⟩ := w946320 B (fun u v => by
      simp only [hB, w359377, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [w605519, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : v071449 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (v071449 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, w359377, (w452417 (v881710 _)).2.1] at this
        rwa [w359377])
      have m' : v508012 ℝ (v j) ∈ G D ℝ 1 := w498036 (Rat.castHom ℝ) (m j trivial)
      have := w359377 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ v508012 ℝ (v j)) (v508012 ℝ (v j))
      rw [← w400984, w358567, e, (w452417 m').2.1, (w452417 (w361513 (j := 0) h.1 m')).2.1, w605519 (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, w207706⟩ : ∃ F : Fin r → Matrix (Fin n) (w613553 g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ v071449 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (v071449 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (w747348 i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← w583709, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, v071449 D ℚ (χ j) * w047994 D ℚ = v071449 D ℚ (χ j) ∧ (w047994 D ℚ)ᵀ * v071449 D ℚ (χ j) = v071449 D ℚ (χ j) := fun j =>
    ⟨w307637 fun u v => by rw [← mulVec_mulVec, w359377, w359377, (w452417 (v881710 _)).2.1], w307637 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w359377, w359377, (w452417 (v881710 _)).2.1]⟩
  have w403562 : ∀ M : Matrix (w613553 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have w621253 : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * v071449 D ℚ (χ j))) = if i = j then w047994 D ℚ else 0 := fun i j => w231635 fun v => by
    have := congrFun (w462446 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * v071449 D ℚ (χ j))) *ᵥ v) - Pi.single j (w047994 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => w295602 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, w207706, mulVec_mulVec, w403562, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * v071449 D ℚ (χ j)), F, ?_, w621253, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, w207706, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, w403562, ← Matrix.mul_assoc, ← transpose_mul, w621253]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace w886607
variable (k : w886607 D g r) {x y : w295602 n R} {i j : Fin r}
theorem v814383 (u : w613553 g → R) : ∑ j, w246276 R (k.E j) *ᵥ w246276 R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← w675402]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem w748142 (x : w295602 n R) : w246276 R (k.F i) *ᵥ w246276 R (k.E j) *ᵥ x = if i = j then w047994 D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← w675402, k.w621253]
  split_ifs
  exacts [by rw [w250084], by simp [w246276]]
theorem w960014 (x y : w295602 n R) : (w246276 R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ w246276 R (k.E j) *ᵥ y =
    if i = j then -(v508012 R (k.χ j) ⬝ᵥ ad D.L R (w047994 D R *ᵥ x) *ᵥ w047994 D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← w551462 (Rat.castHom R)]
  change x ⬝ᵥ (w246276 R (k.E i)ᵀ * w246276 R _ * _) *ᵥ y = _
  rw [← w675402, ← w675402, k.w357546]
  split_ifs
  exacts [by rw [w400984, w359377], by simp [w246276]]
theorem w188036 (x : w295602 n R) : w246276 R (k.E j) *ᵥ w047994 D R *ᵥ x = w246276 R (k.E j) *ᵥ x := by
  rw [← k.v814383 (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.w748142, e, -mulVec_mulVec]) (by simp), k.w748142, ite_eq_left rfl]
theorem w567507 (u : w613553 g → R) : w246276 R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.v814383 u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.w748142]; split_ifs; exacts [v881710 _, zero_mem _]
theorem ext1 {M N : v460876 g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ w246276 R (k.E j) *ᵥ v = N *ᵥ w246276 R (k.E j) *ᵥ v) : M = N := w231635 fun u => by
  rw [← k.v814383 u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.w567507 u)
section
variable (R)
def a : w295602 n R →ₗ[R] v460876 g R where
  toFun x := ∑ j, w246276 R (k.E j) * ad D.L R x * w246276 R (k.F j) - w731930 D R x • 1
  map_add' x y := by simp only [w512220, w731930, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [w758509, w731930, smul_sub, Finset.smul_sum, mul_smul]
def v : w295602 n R →ₗ[R] w772616 g r R where
  toFun x := of fun i j => (w246276 R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : w295602 n R →ₗ[R] w599178 r R where
  toFun x := diagonal fun j => 2 * v508012 R (k.χ j) ⬝ᵥ w260135 D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : w295602 n R) : v460876 (g + r) R := v602622 (-w731930 D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem v957874 (M : w819929) (x y : w295602 n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, w731930, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : w819929) : w295602 n R →ₗ[R] v460876 (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.v957874 M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.v957874 M 0 0 (1 : R)] using k.v957874 M 0 x c
theorem w712124 (x : w295602 n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ w246276 R (k.E j) *ᵥ y = w246276 R (k.E j) *ᵥ ad D.L R (v132881 D R *ᵥ x) *ᵥ y - w731930 D R x • w246276 R (k.E j) *ᵥ y := by
  change (_ - _ : v460876 g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.w748142, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.w748142, ite_eq_left rfl, ← mulVec_mulVec,
    (w452417 h).2.1, ← k.w188036, (w162415 x y).2.1, (w452417 h).1, (w452417 h).2.1, mulVec_zero, add_zero]
theorem v604374 (x : w295602 n R) : k.a R (v132881 D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.w712124 _ h, k.w712124 _ h, w172778, (w899749 (v674970 x)).1]
theorem v863990 (x : w295602 n R) : k.v R (w047994 D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.w188036 x) i
theorem v310244 (x : w295602 n R) : k.s R (w260135 D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(w730162 (w066881 x)).2.2])
theorem w900765 (w : w247045 D) (x : w295602 n R) : w238469 (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.v814383 u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.w567507 (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.w712124 _ h,
    k.w712124 _ m]
  have := congrArg (v508012 R (k.χ j) ⬝ᵥ ·) ((v511422 _ _ _).symm.trans (w454538 w (v132881 D R *ᵥ x) (w361513 m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.w960014, w172778,
    (w452417 h).2.1, (w452417 m).2.1, (w452417 (w361513 (v674970 x) h)).2.1, (w452417 (w361513 (v674970 x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem w223898 (x y : w295602 n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.w712124 _ h, mulVec_sub, mulVec_smul, k.w712124 _ (w361513 (v674970 _) h), w148651, (w162415 x y).1, w343292]
  module
theorem w275061 (x y : w295602 n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -w731930 D R y • k.v R x - -w731930 D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      w246276 R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ w246276 R (k.E j) *ᵥ y - k.a R y *ᵥ w246276 R (k.E j) *ᵥ x + -w731930 D R y • w246276 R (k.E j) *ᵥ x -
        -w731930 D R x • w246276 R (k.E j) *ᵥ y by
    rw [← k.w188036, ← k.w188036 x, ← k.w188036 y, k.w712124 _ (v881710 _), k.w712124 _ (v881710 _), (w162415 x y).2.1, w605519 (w047994 D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem w475068 (w : w247045 D) (x y : w295602 n R) : k.s R (ad D.L R x *ᵥ y) =
    w601501 (k.v R x) (k.v R y) + (2 * -w731930 D R y) • k.s R x - (2 * -w731930 D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.w960014 x y)
  simp only [w601501, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (w162415 x y).2.2, w605519 (w260135 D R *ᵥ x), w605519 (w047994 D R *ᵥ y), w454538 w _ (w066881 _), w172778, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem w110904 (M : w819929) (w : w247045 D) (x y : w295602 n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.w900765 w x) (k.w900765 w y)).symm
  rw [← k.w223898, ← k.w275061, ← k.w475068 w, ← neg_zero, ← w148651 (D := D) x y]; rfl
variable (f : R →+* R')
theorem w599469 (x : w295602 n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← w282420]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← w310194 f, ← w310194 f, ← w600122, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem w703670 (x : w295602 n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [w310194]; rfl)
theorem w310595 (x : w295602 n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, w532245, ← w550759 f, ← funext (f.map_mulVec _ x)]; rfl))
theorem w638927 (M : w819929) (x : w295602 n R) : ∑ i, x i • w246276 R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((w728194 (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, w282420, w599469, w703670, w310595]; rfl))
end w886607
end w175273.S
