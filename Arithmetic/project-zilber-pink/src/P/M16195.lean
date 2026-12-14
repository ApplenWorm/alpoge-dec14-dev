import P.M39530

set_option autoImplicit false

noncomputable section
namespace w228282.w240050
open Matrix Complex w810138 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w659188 {R : Type} [Field R] (c c' : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w228282.w599178 r R) :
    v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') :=
  (map_add (w906864 g r R) (c, a, v, S) (c', a', v', S')).symm

theorem w496237 {R : Type} [Field R] {c : R} {a a' : v460876 g R} {v v' : w772616 g r R} {S S' : w228282.w599178 r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : v602622 c a v S = v602622 c a' v' S' := by rw [h1, h2, h3]

theorem w713548 (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : v509967 A =
    v602622 0 (v509967 (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine w116514 fun x y => ?_
  rw [w338618, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [v509967, w694113, h.apply]

theorem w447372 (v : w772616 g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    w601501 v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [w601501, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def w555825 (X Z : Matrix (Fin g) (Fin g) ℝ) : v460876 g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def w284578 (j : v460876 g ℝ) (v : w772616 g r ℝ) : v460876 (g + r) ℝ := v602622 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • w601501 v (j * v)))

theorem w781215 (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : w772616 g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |w284578 (w555825 X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × w772616 g r ℝ => w555825 p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × w772616 g r ℝ =>
      w284578 (w555825 p.1 p.2.1) p.2.2 := by
    refine (w906864 g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × w772616 g r ℝ => ((0 : ℝ), w555825 p.1 p.2.1, -(w555825 p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • w601501 p.2.2 (w555825 p.1 p.2.1 * p.2.2)))) ?_
    unfold w601501
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : w613553 (g + r) × w613553 (g + r), |w284578 (w555825 p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : w613553 (g + r) × w613553 (g + r) =>
    |w284578 (w555825 X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem w451677 {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    v602622 0 (w040329 (v918804 T)) (-(w040329 (v918804 T) * w340883 T)) (-(w833695 T).map im - (2 : ℝ)⁻¹ • w601501 (w340883 T) (w040329 (v918804 T) * w340883 T)) +
      v509967 (T.map im) = w284578 (w555825 ((v918804 T).map re) ((v918804 T).map im)⁻¹) (w340883 T) := by
  have e1 : w555825 ((v918804 T).map re) ((v918804 T).map im)⁻¹ = w040329 (v918804 T) + v509967 ((v918804 T).map im) := by
    simp [w555825, w040329, v509967, fromBlocks_add]
  have e2 : v509967 ((v918804 T).map im) * w340883 T = -fromRows ((w476996 T).map im) 0 := by
    rw [v509967, w340883, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((v918804 T).map im).PosDef from h.2.2).isUnit)]
  rw [w713548 _ (h.1.map _), e1, w284578, Matrix.add_mul, e2, w659188, add_zero]
  refine w496237 rfl ?_ ?_
  · show _ + fromRows ((w476996 T).map im) 0 = -(_ + -_)
    abel
  · have w694113 : w601501 (w340883 T) (w040329 (v918804 T) * w340883 T + -fromRows ((w476996 T).map im) 0) =
        w601501 (w340883 T) (w040329 (v918804 T) * w340883 T) - w601501 (w340883 T) (fromRows ((w476996 T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (w176804 g r ℝ (w340883 T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • w601501 _ _)
    rw [w694113, w447372]
    ext i j
    simp [w833695, v708981, Matrix.mul_apply]
    ring

theorem w472278 (p q : w772616 g r ℝ) : v708981 (w601501 p q) = w601501 (v708981 p) (v708981 q) := by
  have w513829 : v708981 (J (Fin g) ℝ) = J (Fin g) ℂ := w551462 ofRealHom
  have hs : ∀ A B : w228282.w599178 r ℝ, v708981 (A - B) = v708981 A - v708981 B := fun A B => by ext; simp [v708981]
  simp only [w601501, hs, w203413, w513829]
  rfl

theorem w305471 (l1 : v804937) (m1 : w819929) (w258653 : w781981) (𝔥 : Lie (g + r)) {T : w300491 (g + r)} (h : w228282.w668408 𝔥 T) :
    v708981 (v602622 0 (w040329 (v918804 T)) (-(w040329 (v918804 T) * w340883 T))
      (-(w833695 T).map im - (2 : ℝ)⁻¹ • w601501 (w340883 T) (w040329 (v918804 T) * w340883 T))) ∈ w228282.v015092 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : v708981 (w040329 (v918804 T)) ∈ w852854 g := w666946 ofRealHom ((l1 g).1 (v918804 T) a1.2).2.1
  rw [(w258653 g r T a1).2.2.1] at a3
  have w779527 : w176804 g r ℂ (v708981 (w340883 T)) (v708981 (w040329 (v918804 T) * w340883 T)) = v708981 (w601501 (w340883 T) (w040329 (v918804 T) * w340883 T)) :=
    (w472278 _ _).symm
  have w626790 := w203413 (w040329 (v918804 T)) (w340883 T)
  generalize w040329 (v918804 T) * w340883 T = w at *
  generalize w601501 (w340883 T) w = β at *
  have w531508 : w906864 g r ℂ (I, v708981 (w040329 (v918804 T)), I • v708981 (w340883 T) - v708981 w, (2 * I) • w833695 T - (2 : ℂ)⁻¹ • v708981 β) ∈ w228282.v015092 𝔥 := a3
  have hcj : ∀ c a b S, w391106 (w906864 g r ℂ (c, a, b, S)) = w906864 g r ℂ (starRingEnd ℂ c, w391106 a, w391106 b, w391106 S) :=
    (v627290 m1 𝔥 hp).conj
  have w751357 : ∀ c a b S c' a' b' S', a ∈ w852854 g → a' ∈ w852854 g → ad (w906864 g r ℂ (c, a, b, S)) (w906864 g r ℂ (c', a', b', S')) =
      w906864 g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', w176804 g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (v627290 m1 𝔥 hp).w059037
  have w560602 : w391106 _ ∈ w228282.v015092 𝔥 := w963228 𝔥 w531508
  rw [hcj] at w560602
  have R : w906864 g r ℂ (0, v708981 (w040329 (v918804 T)), -v708981 w, -(2 : ℂ) • v708981 ((w833695 T).map im) - (2 : ℂ)⁻¹ • v708981 β) ∈ w228282.v015092 𝔥 := by
    convert (w228282.v015092 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem w531508 w560602) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [v708981, w391106] <;> ring
  have W : w906864 g r ℂ (1, 0, v708981 (w340883 T), w833695 T + w391106 (w833695 T)) ∈ w228282.v015092 𝔥 := by
    convert (w228282.v015092 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem w531508 w560602) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [v708981, w391106] <;> ring
  have U := w267521 𝔥 _ W _ R
  rw [w751357 _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, w779527, ← w626790] at U
  convert add_mem R ((w228282.v015092 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (w728194 ofRealHom _ _ _ _).trans ?_
  show w906864 g r ℂ (ofRealHom 0, v708981 (w040329 (v918804 T)), v708981 (-w), v708981 (-(w833695 T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [v620455]) (Prod.ext ?_ ?_)))
  · ext
    simp [v708981]
  · ext
    simp [v708981]
    ring

theorem w695023 (l1 : v804937) (w166225 : w556393) (w811016 : w753698) (m1 : w819929) (w258653 : w781981) (w475316 : w149117) : w705103 := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨w455591 l1 w166225 w811016 m1 w258653 w475316 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (w267521 𝔥) T Δ h
    have b := shift _ (w267521 𝔥) (T + Δ) (-Δ) (by rw [w534527]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(w494303 w258653 h₀.1).2.1, Matrix.smul_mul, w856237, smul_zero]
  · rw [(w494303 w258653 h₀.1).2.1, Matrix.mul_assoc, (w494303 w258653 h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, w805591, w073643, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := w781215 g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (w228282.v015092 𝔥).smul_mem (-I) (w305471 l1 m1 w258653 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, w583709, -, w810668, w623347⟩ := hT.2.1
  obtain ⟨Z, w617143, -, w209388⟩ := w810138.v028199.w123946.w365147 ((v918804 T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (w583709 a) (sq_nonneg _)) hc.le) (w810668 m)
  have k := hC ((v918804 T).map re) Z (w340883 T) (fun a b => le_max_of_le_left ((w623347 a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (w209388 a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv w617143, ← w451677 h.1] at k
  generalize v602622 0 (w040329 (v918804 T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (w313223 hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [v708981, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [v708981, v509967, add_comm]

end w228282.w240050
