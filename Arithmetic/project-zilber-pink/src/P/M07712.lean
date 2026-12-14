import P.M58252
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem w274312 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem w910061 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ w821985 K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((w274312 l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((w821985 K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem w990178 [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, w274312]
theorem w484823 [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), w274312, mul_comm (l _)]
theorem w307899 (D : Matrix m n ℚ) : v708981 (w343542 D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem w203413 [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : v708981 (A * B) = v708981 A * v708981 B :=
  Matrix.map_mul (f := ofRealHom)
theorem w932100 [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : w343542 (A * B) = w343542 A * w343542 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem w728194 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : v460876 g ℂ) (v : w772616 g r ℂ) (S : w599178 r ℂ) :
    (v602622 c a v S).map l = v602622 (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← w794504 ℂ, ← w801420, w484823, w794504]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective j
  rw [map_apply, v602622, v602622, w001122, w001122, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def v694194 : w599178 r R →ₗ[R] w599178 r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem w125699 {S : w599178 r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem w237022 (x y : w772616 g r R) : w601501 (x * D) (y * D) = Dᵀ * w601501 x y * D := by
  simp only [w601501, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def v054334 (m1 : w819929) : (R × v460876 g R × w772616 g r R × w599178 r R) →ₗ[R] v460876 (g + r') R :=
  w906864 R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (v694194 D)))
theorem w918351 (m1 : w819929) (x y : R × v460876 g R × w772616 g r R × w599178 r R) (h : w238469 x.2.1) (h' : w238469 y.2.1) :
    ∃ z, w906864 R m1 z = ⁅w906864 R m1 x, w906864 R m1 y⁆ ∧ v054334 D m1 z = ⁅v054334 D m1 x, v054334 D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : v460876 g R) v S, v054334 D m1 (c, a, v, S) = v602622 c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (w474558 c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, w474558 _ _ _ _ _ _ m1 h h']
  simp only [w237022, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem w111125 (τ : w300491 g) (v : w772616 g r ℝ) (s : w300491 r) : w476996 (v749107 τ v s) = w805591 τ * v708981 v := by
  ext i j
  simp only [w476996, v749107, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem w929001 (τ : w300491 g) (v : w772616 g r ℝ) (s : w300491 r) : (v749107 τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((v708981 v.toRows₂)ᵀ * (w805591 τ * v708981 v) + (w805591 τ * v708981 v)ᵀ * v708981 v.toRows₂) := by
  ext i j
  simp only [v749107, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : w819929) {𝔩 𝔪 : Lie (g + r)} {T : w300491 (g + r)}
theorem w938784 {c a v S} (h : v602622 c a v S ∈ 𝔩) : v602622 c a (v * D) (Dᵀ * S * D) ∈ v132842 D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem w533356 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : v460876 g ℂ) (v : w772616 g r ℂ) (S : w599178 r ℂ) :
    (v602622 c a (v * v708981 (w343542 D)) ((v708981 (w343542 D))ᵀ * S * v708981 (w343542 D))).map l = v602622 (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [w728194, w307899, w484823, w484823, w990178]
theorem w234461 (w894543 : w907858) (hT : T ∈ w982834 g r) : pull D T ∈ w982834 g r' ∧ v918804 (pull D T) = v918804 T ∧
    w340883 (pull D T) = w340883 T * w343542 D ∧ w833695 (pull D T) = (v708981 (w343542 D))ᵀ * w833695 T * v708981 (w343542 D) :=
  have h := (w894543 g r').2.1 (v918804 T) hT.2 (w340883 T * w343542 D) _ (w125699 (v708981 (w343542 D)) ((w894543 g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem w113968 (w894543 : w907858) (w258653 : w781981) (hT : T ∈ w982834 g r) : ∃ v S, w779923 T = v602622 I (v708981 (w040329 (v918804 T))) v S ∧
    w779923 (pull D T) = v602622 I (v708981 (w040329 (v918804 T))) (v * v708981 (w343542 D)) ((v708981 (w343542 D))ᵀ * S * v708981 (w343542 D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := w234461 D w894543 hT
  refine ⟨_, _, (w258653 g r T hT).2.2.1, ?_⟩
  rw [(w258653 g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (w040329 _), w237022]
  simp only [w203413, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem w845916 (hp : ∀ A ∈ 𝔩, w155687 A) {A} : A ∈ v132842 D 𝔩 ↔ ∃ c a v S, v602622 c a v S ∈ 𝔩 ∧ A = v602622 c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, v602622 c a v S ∈ 𝔩 ∧ A = v602622 c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (w906864 ℚ m1)).map (v054334 D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := w918351 D m1 x y (w240889 m1 (hp _ hx)).1 (w240889 m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem w507522 (hp : ∀ A ∈ 𝔩, w155687 A) : ∀ A ∈ v132842 D 𝔩, w155687 A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (w845916 D m1 hp).1 h
  (w294847 m1).2 ⟨c, a, _, _, (w240889 m1 (hp _ h)).1, w125699 D (w240889 m1 (hp _ h)).2, e⟩
theorem w401895 (hp : ∀ A ∈ 𝔩, w155687 A) (hp' : ∀ A ∈ 𝔪, w155687 A) (h : 𝔪 ≤ 𝔩.normalizer) : v132842 D 𝔪 ≤ (v132842 D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (w845916 D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (w845916 D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := w918351 D m1 (c, a, v, S) (c', a', v', S') (w240889 m1 (hp' _ h1)).1 (w240889 m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (w938784 D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem w833297 (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (hT : T ∈ w982834 g r) : v804134 (pull D T) = v132842 D (v804134 T) := by
  obtain ⟨v, S, e1, e2⟩ := w113968 D w894543 w258653 hT
  obtain ⟨a1, a2, -⟩ := (w743280 g r).2.2 T hT
  obtain ⟨w747348, w583709, -⟩ := (w743280 g r').2.2 _ (w234461 D w894543 hT).1
  have h1 := (w910061 (U := (v804134 (pull D T)).toSubmodule)).1 w747348.2.2
  simp only [e2, w533356] at h1
  refine le_antisymm (w583709 _ ((w910061 (U := (v132842 D (v804134 T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (w910061 (U := (v804134 T).toSubmodule)).1 a1.2.2 l
    rw [e1, w728194] at this
    rw [e2, w533356]
    exact w938784 D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (w845916 D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((v804134 (pull D T)).toSubmodule.comap (v054334 D m1)).map (w906864 ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := w918351 D m1 x y (w240889 m1 (w747348.2.1 _ hx)).1 (w240889 m1 (w747348.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (v804134 (pull D T) : Set _)) h2 ((v804134 _).lie_mem hx hy), h1⟩⟩
    ((w910061 (U := ((v804134 (pull D T)).toSubmodule.comap (v054334 D m1)).map (w906864 ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, w728194]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (w108492 c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (v804134 _).add_mem h3 ((v804134 _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [v708981]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [v694194, Matrix.mul_apply]
theorem w063259 (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (h : w496948 𝔩 T) : w496948 (v132842 D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (w743280 g r).2.2 T h.1
  rw [((w743280 g r').2.2 _ (w234461 D w894543 h.1).1).2.2.2.1 _ (w507522 D m1 h.2.1), w833297 D m1 w894543 w258653 w743280 h.1]
  exact w401895 D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem w995978 (w894543 : w907858) (w258653 : w781981) (hT : T ∈ w982834 g r) : pull D '' v460018 𝔩 T ⊆ v460018 (v132842 D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := w113968 D w894543 w258653 hT
  obtain ⟨v', S', w791086, w376330⟩ := w113968 D w894543 w258653 h.1
  refine ⟨(w234461 D w894543 h.1).1, (w910061 (U := (v132842 D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (w910061 (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, w791086, w979114 _ _ _ _ _ _ _ _ m1, w728194] at this
  rw [e2, w376330, w979114 _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, w533356]
  exact w938784 D this

theorem w122236 (l1 : v804937) (w166225 : w810138.w556393) (w285968 : w129794) (w485162 : w814132) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w605206 : w537219) (h : w496948 𝔩 T)
    (hw : v599993 g r ∈ v804134 T) : v460018 (v132842 D 𝔩) (pull D T) ⊆ pull D '' v460018 𝔩 T ∧ ∀ 𝔢 : Sub r, v482476 g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → w457948 (v132842 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ w457948 𝔩 T := by
  have hp := h.2.1
  have h' := w063259 D m1 w894543 w258653 w743280 h
  obtain ⟨a1, -, -, a2, -⟩ := (w743280 g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : v599993 g r' ∈ (v132842 D 𝔩).normalizer := w401895 D m1 hp a1.2.1 hn (by
    simpa only [v599993, Matrix.zero_mul, Matrix.mul_zero] using w938784 D hw)
  obtain ⟨c0, c1, c2, w915672⟩ := w234461 D w894543 h.1
  obtain ⟨-, w583709, w462446, w810668⟩ := w605206 g r T h.1
  obtain ⟨t, -, -, w623347⟩ := w462446 𝔩 hp (hn hw)
  obtain ⟨n1, w247127, d1⟩ := w623347 h
  obtain ⟨-, w493100, w658652, -⟩ := w605206 g r' _ c0
  obtain ⟨t', -, -, w331920⟩ := w658652 _ h'.2.1 hw'
  obtain ⟨w353704, w570230, w282388⟩ := w331920 h'
  have w570428 := ((w583709 _ _ _ t).2.1 n1).1
  have w780395 := ((w493100 _ _ _ t').2.1 w353704).1
  rw [c1] at w780395 w282388
  rw [c1, c2, w915672] at w570230
  have dec : ∀ {c a v S}, v602622 c a v S ∈ v132842 D 𝔩 → (∃ c', v602622 c' a 0 0 ∈ 𝔩) ∧
      v ∈ (v527400 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (v638756 𝔩).map (v694194 D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (w845916 D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (w108492 _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨w450000, w456038, w475049⟩ := w582376 m1 hp (hn hw) h1
    exact ⟨⟨_, w450000⟩, ⟨_, w456038, rfl⟩, _, w475049, rfl⟩
  have f1 : v527400 (v132842 D 𝔩) ≤ _ := fun _ h => (dec ((w993607 m1).1 h)).2.1
  have f2 : v638756 (v132842 D 𝔩) ≤ _ := fun _ h => (dec ((w746400 m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (w040329 (v918804 T)) - LinearMap.mulRight ℝ (w040329 (v918804 T))
  have w085608 : w398963 (v918797 (v132842 D 𝔩)) ⊓ v034485 (v918804 T) ≤ w398963 (v918797 𝔩) := fun Y hY => by
    have w456038 : ad Y ∈ w398963 (v918797 𝔩) := w133187 (U := (v918797 (v132842 D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((w058410 m1 h'.2.1).1 ha)).1
      refine w133187 (U := (w810138.v804134 (v918804 T)).toSubmodule) _ (LinearMap.mulRight ℝ (w343542 a) - LinearMap.mulLeft ℝ (w343542 a))
        (fun x hx => ?_) _ ((w285968 g).2.2.2.2 _ h.1.2).1.2.2
      have w475049 := (w058410 m1 a1.2.1).1 ((w810668 hw).ge hx)
      have w303567 := (𝔩.mem_normalizer_iff _).1 (hn w475049) _ hc
      rw [w474558 _ _ _ _ _ _ m1 (w240889 m1 (a1.2.1 _ w475049)).1 (w240889 m1 (hp _ hc)).1] at w303567
      have w824431 := w706163 (K := (v918797 𝔩).toSubmodule) ((w058410 m1 hp).2 (w582376 m1 hp (hn hw) w303567).1)
      rw [w562637, map_sub, ← w562637, ← w562637, w932100, w932100] at w824431
      exact w824431) Y hY.1
    have w475049 : ad (ad Y) ∈ w398963 (v918797 𝔩) := w133187 (U := (v918797 𝔩).toSubmodule) _ ad w570428.2.2 _ w456038
    have w303567 : Y * w040329 (v918804 T) = -(w040329 (v918804 T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have w824431 : ∀ Z, w040329 (v918804 T) * (w040329 (v918804 T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ w570428.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((w398963 (v918797 𝔩)).smul_mem (-4⁻¹) w475049)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      w303567, w824431, mul_neg, neg_mul]
    module
  have _ := w166225
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [w570230] at hX
    obtain ⟨x0, x1, w838305, w862646⟩ := hX
    obtain ⟨w368453, w456038, w475049, w303567, -⟩ := (w485162 g _ _).1 w780395
    rw [← w303567] at x1
    obtain ⟨x, hx, ex⟩ := w133187 ((w821985 ℝ (v527400 𝔩)).map (mulRightLinearMap _ ℝ (w343542 D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, w706163 hz, (w932100 z D).symm⟩) _ w838305
    obtain ⟨y, hy, w445233⟩ := w133187 ((w821985 ℂ (v638756 𝔩)).map (v694194 (v708981 (w343542 D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [w307899]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans 
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ w862646
    obtain ⟨w253539, w223984, y2, w501625, -⟩ := (w894543 g r).2.1 _ x1.1 (w340883 T + x) _ (((w894543 g r).1 T h.1).2.1.add (w173464 ℂ t.2.1 y hy))
    refine ⟨_, w247127.ge ⟨w253539, ?_, by rwa [y2, add_sub_cancel_left], by rwa [w501625, add_sub_cancel_left]⟩, ?_⟩
    · rw [w223984]
      exact ⟨x1.1, w414560 ℝ (A := w368453.toSubmodule) (w475049.2 _ ((inf_le_inf_right _
        (w414560 ℝ (A := w368453.toSubmodule) w456038)).trans w085608)) x1.2⟩
    · rw [pull, w223984, y2, w501625, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * w343542 D = w340883 X - _ from ex,
        show (v708981 (w343542 D))ᵀ * y * v708981 (w343542 D) = w833695 X - _ from w445233, add_sub_cancel, add_sub_cancel]
      exact ((w894543 g r').1 X x0).1
  · have w450000 : w810138.w457948 (v918797 (v132842 D 𝔩)) (v918804 T) ≤ w810138.w457948 (v918797 𝔩) (v918804 T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf w085608 inf_le_right))
    have w456038 := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have w475049 := Submodule.finrank_mono f2
    have w303567 := LinearMap.finrank_range_add_finrank_ker ((v694194 D).domRestrict (v638756 𝔩))
    have w824431 := Submodule.finrank_mono (s := 𝔢.comap (v638756 𝔩).subtype) (t := LinearMap.ker ((v694194 D).domRestrict (v638756 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (w746400 m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at w824431
    rw [LinearMap.range_domRestrict] at w303567
    linarith [(add_le_add w475049 w824431).trans_eq w303567]

theorem w736773 (w066881 : w867821) (b : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, w155687 A) (c : w773707 (v453658 1 b s) 𝔩 𝔪) :
    ∀ A ∈ v132842 D 𝔩, v453658 1 (b * D) (Dᵀ * s * D) * A * (v453658 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ v132842 D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (w845916 D m1 hp).1 hA
  have ha := (w240889 m1 (hp _ h)).1
  rw [c, w580742 w066881 (one_mem _) b hs t ha] at h
  rw [w580742 w066881 (one_mem _) _ (w125699 D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (w938784 D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, w237022, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem w122159 (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (b : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm)
    (hT : T ∈ w982834 g r) : pull D (w913766 (v453658 1 b s) T) = w913766 (v453658 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, w915672⟩ := w234461 D w894543 hT
  obtain ⟨a1, a2, a3⟩ := w902978 w079641 m1 w894543 hT b hs
  obtain ⟨w747348, w583709, w462446⟩ := w902978 w079641 m1 w894543 c0 (b * D) (w125699 D hs)
  rw [← ((w894543 g r').1 _ ((w258653 g r' _ c0).2.2.2 _ (w679962 w066881 (one_mem _) (b * D) (w125699 D hs))).1).1, w747348, w583709, w462446, c1, c2,
    w915672, pull, a1, a2, a3, w932100, w932100, w932100, w237022, show w343542 Dᵀ = (w343542 D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (w343542 D), ← Matrix.add_mul _ _ (w343542 D), ← Matrix.mul_add (w343542 D)ᵀ, w203413, w203413,
    Matrix.mul_add, Matrix.add_mul _ _ (v708981 _)]
  rfl
omit m1 in
theorem w540423 (l1 : v804937) (w079641 : v972529) (w166225 : w810138.w556393) (w285968 : w129794) (w485162 : w814132) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981)
    (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) : w116636 := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => w845916 D m1 hp⟩
  have e := ((w894543 g r).1 T hT).1
  have c0 := (w234461 D w894543 hT).1
  refine ⟨c0, w833297 D m1 w894543 w258653 w743280 hT, ?_, ?_, fun 𝔩 h => ⟨w063259 D m1 w894543 w258653 w743280 h, ?_⟩⟩
  · rw [← congrArg w476996 e, pull, w111125, w111125, w203413, Matrix.mul_assoc]
  · rw [← congrArg (fun X : w300491 (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, w929001, w929001,
      show (w340883 T * w343542 D).toRows₂ = (w340883 T).toRows₂ * w343542 D from rfl]
    simp only [w203413, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := w605206 g r T hT
  have w837989 := w679962 w066881 (one_mem _) b hs
  have pq' := w679962 w066881 (one_mem _) (b * D) (w125699 D hs)
  obtain ⟨𝔪, c⟩ := w922011 (w315547 w837989) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((w399601 g r _ w837989).2.2.2 _ _ c).2.2 T hT
  have c' : w773707 (v453658 1 (b * D) (Dᵀ * s * D)) (v132842 D 𝔩) (v132842 D 𝔪) := fun A => ⟨w736773 D m1 w066881 b hs h.2.1 c A, fun hA => by
    have := w736773 D m1 w066881 (-b) hs.neg (a1 h).2.1 (w977769 w066881 b s ▸ w066414 (w315547 w837989) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← w977769 w066881, nonsing_inv_nonsing_inv _ (w315547 pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (w315547 pq'),
      nonsing_inv_mul_cancel_left _ _ (w315547 pq')] at this⟩
  obtain ⟨-, -, w583709, w462446⟩ := ((w399601 g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨w456038, w475049⟩ := w122236 D m1 l1 w166225 w285968 w485162 w894543 w258653 w743280 w605206 (a1 h) hw
  rw [w122159 D m1 w079641 w066881 w894543 w258653 b hs hT] at w456038 w475049
  rw [← a2, ← w583709] at w456038
  rw [a3, w462446] at w475049
  refine ⟨(w995978 D m1 w894543 w258653 hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => w475049 𝔢 ((w907795 (w315547 w837989) ((w399601 g r _ w837989).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := w456038 ⟨X, hX, rfl⟩
  have can := fun Z w512847 => w891188 w079641 w258653 w399601 (w399601 g r' _ pq').1 (T := Z) w512847
  rw [nonsing_inv_nonsing_inv _ (w315547 pq')] at can
  rw [w122159 D m1 w079641 w066881 w894543 w258653 b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (w234461 D w894543 hY.1).1, e1, can X hX.1]⟩

end w228282.w556393
