import P.M02963
import P.M04322

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w230523 (v407895 w142498 w011396 w704041 Std w707904)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem w238517 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (w236842 κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [w236842, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem w753776 (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    v407895 (w236842 κ E) x y = ∑ j, v407895 E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (w236842 κ E).map (Int.cast : ℤ → ℝ) = w236842 κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [v407895, this, ← w238517, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem w121036 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : w236842 κ A * w236842 κ A = -1 := by
  rw [w236842, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem w442639 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : w704041 E J) : w704041 (w236842 κ E) (w236842 κ J) where
  w313531 := by
    rw [w236842, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.w313531)
  w317477 := by
    rw [w236842, det_blockDiagonal, Finset.prod_const]
    exact h.w317477.pow _
  sq := w121036 h.sq
  sym x y := by simp only [w753776, w238517, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [w142498, w753776, w238517]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, v407895], (h.pos _ e).le]
theorem w133574 {E : Matrix ι ι ℤ} (h : Std E) : Std (w236842 κ E) := ⟨w121036 h.1, fun p q => by
  rw [w236842, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem w549892 {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ w821985 K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ w821985 K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem w756336 (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ w821985 K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem w932100 {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : w343542 (x * y) = w343542 x * w343542 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem w141811 (w285968 : w129794) {τ : w300491 g} (h : τ ∈ w499241 g) {U : Submodule ℚ (w228282.w772616 g r ℚ)}
    (st : ∀ a ∈ w810138.v804134 τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, w040329 τ * w343542 w ∈ w821985 ℝ U := fun w hw =>
  (Submodule.span_le (p := (w821985 ℝ U).comap (mulRightLinearMap _ ℝ (w343542 w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change w343542 a * w343542 w ∈ w821985 ℝ U
    rw [← w932100]
    exact w756336 ℝ (st a ha w hw)) ((w285968 g).2.2.2.2 τ h).1.2.2

theorem w656596 (f : Frame) {τ : w300491 g} (h : τ ∈ w499241 g) {v} {v₀ v₁ : w228282.w772616 g r ℚ} {U U₁ : Submodule ℚ (w228282.w772616 g r ℚ)} (m : w381577 τ v v₀ U)
    (st : ∀ a ∈ w810138.v804134 τ, ∀ w ∈ U₁, a * w ∈ U₁) (w573381 : v + w343542 v₁ ∈ w821985 ℝ U₁) : U ≤ U₁ := by
  have d := w307556 f.w831488 f.w587991 (v560712 f.w831488) g
  let c : w228282.w772616 g r ℝ →ₗ[ℝ] w613553 g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |w236842 (Fin r) (-w040329 τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, w182631, -⟩ := (w230523.v357555 _).choose_spec _ _ ((w821985 ℝ U₁).map c) X (w442639 (d.2 τ h).1.w455305) (w133574 d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := w230523.w542386 (of fun p _ : w613553 g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (w756336 ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-w040329 τ * x, ?_, funext fun p => (congrFun (w238517 (-w040329 τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (w821985 ℝ U₁).comap (mulLeftLinearMap _ ℝ (-w040329 τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -w040329 τ * w343542 w ∈ w821985 ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (w141811 f.w229907 h st w hw))
  have k : ∀ x, w230523.w343542 (1 - P) *ᵥ x = x - w230523.w343542 P *ᵥ x := fun x => by
    rw [show w230523.w343542 (1 - P) = 1 - w230523.w343542 P from (map_sub w230523.w735801 _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ w707904 (w236842 (Fin r) (-w040329 τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * w230523.w343542 P = _ from w182631]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem w573381)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (w343542 w))
  suffices H : w230523.w343542 Q *ᵥ c (w343542 w) = 0 by
    obtain rfl : y = w343542 w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact w549892 (K := ℝ) hy
  clear hy e p1 p2 w182631 k hX d f h st w573381
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [w236842, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, w230523.w343542, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem w568249 {L : Sub r} {x : w599178 r ℝ} (h : x ∈ w821985 ℝ L) : v708981 x ∈ w821985 ℂ L :=
  (Submodule.span_le (p := ((w821985 ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact w756336 ℂ hy) h

theorem w206354 {U : Submodule ℚ (w228282.w772616 g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, w601501 v w ∈ L) {x} (hx : x ∈ w821985 ℝ U) :
    w601501 (w343542 v) x ∈ w821985 ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = w343542 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [w343542, J, one_apply] <;> split_ifs <;> simp
    convert w756336 ℝ (h w hw)
    rw [w601501, w601501, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = w343542 _ - w343542 _
    rw [w932100, w932100, w932100, w932100]
    rfl
  | zero => simp [w601501]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem w842620 {s : w300491 r} {U : Submodule ℚ (w228282.w772616 g r ℚ)} {s₀ L} (m : w838525 s U s₀ L) {s₁ : w599178 r ℚ} {L₁ : Sub r}
    (w419095 : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, w601501 w w' ∈ L₁) (hs : s + v708981 (w343542 s₁) ∈ w821985 ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (w230523.w777873 L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := w230523.w542386 y
  have t : ∀ Y : w599178 r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (w230523.w277309 _ * Y).trace = _
    rw [w230523.w199386, add_mul, trace_add, ← trace_transpose (w230523.w277309 zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (w230523.w277309 zᵀ)ᵀ = w230523.w277309 z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (w419095 Y h), hy Y h, mul_zero]
  have c : ∀ Y : w599178 r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * v708981 (w343542 Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, v708981, w343542]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end w228282.w205746
