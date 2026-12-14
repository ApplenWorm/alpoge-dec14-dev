import P.M79544
noncomputable section
namespace w439130.w618655
namespace w386142
open MvPolynomial V.w052580 w824234

theorem v176007 {R : Type} (a : R) (x : ℕ → R) : v189870 a x 0 = a := rfl

theorem v260245 {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : v189870 a x (n + 1) = x n := rfl

theorem w483977 {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem w227927 (n i : ℕ) (f : ℕ → v107705) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end w386142
open MvPolynomial V.w052580 w824234 w386142

theorem w941708 : w868326 := by
  intro w564485 w344057 out E x hs
  classical
  obtain ⟨n, D, w101355, R, hD, w926297⟩ := v392561 w344057 E x hs
  let h := w564485.code
  let w206100 : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (w101355 k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := w382937 w206100 fun i => if i < w375114 E then aeval (v189870 (X 3) w206100) (R i) * X 1 else 0
  let w694113 : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List v107705 := [v877436 h e1, v877436 h e2, v877436 h w694113]
  let w855227 : (ℕ → ℂ) → (ℕ → ℂ) → v107705 → ℂ := fun x' y c =>
    c.val (w382937 x' fun i => if i < w375114 E then aeval (v189870 (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (w392675 x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (w101355 k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, w855227 x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (w392675 x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (w392675 x' y ∘ fun j => 2 * j) = x' := funext fun j => w610320 x' y j
      rw [aeval_rename, e]
    have h1 : w392675 x' y 1 = y 0 := w329752 x' y 0
    have h3 : w392675 x' y 3 = y 1 := w329752 x' y 1
    have hcons : (fun i => aeval (w392675 x' y) (v189870 (X 3) w206100 i)) = v189870 (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [v176007, aeval_X, h3]
      | succ s => simp only [v260245, w206100, aeval_X, w610320]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (w392675 x' y) (aeval (v189870 (X 3) w206100) p) = aeval (v189870 (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (w392675 x' y) (V t) =
        w382937 x' (fun i => if i < w375114 E then aeval (v189870 (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, w382937]
      split_ifs with ht hi
      · simp only [w206100, aeval_X, w610320]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : v107705, aeval (w392675 x' y) (c.val V) = w855227 x' y c := fun c => by
      rw [← w820787 (aeval (R := ℤ) (w392675 x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w296057]
    simp only [e1, e2, w694113, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      w329752, hc]
  obtain ⟨A, d2, hA, w469865, w469651⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨w456038, w475049, w303567⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp w456038)
    have hE := w926297 (y 1) w475049
    have hz : ∀ l ∈ Finset.range E.length, w855227 x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show w855227 x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, w675895]
      simp only [w855227, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at w303567
    exact one_ne_zero (neg_eq_zero.mp w303567))
  let w010792 : MvPolynomial ℕ ℤ := d2.val X
  have w868084 : ∀ v : ℕ → ℂ, d2.val v = aeval v w010792 := fun v => w748205 v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => v877436 h (w101355 k * w010792)),
    (List.range (w375114 E)).map (fun i => v877436 h (R i * rename Nat.succ w010792)), v877436 h (D * w010792), n, hA, ?_, ?_⟩
  · rw [w296057, map_mul, ← w868084]
    exact mul_ne_zero hD w469865
  intro x' hA' hd' θ hθ c hc
  rw [w296057, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have w973044 : aeval x' w010792 ≠ 0 := right_ne_zero_of_mul hd'
  have w724196 : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (w101355 k) * θ ^ k = 0 := by
    rw [w296057, map_mul, v688272] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => v877436 h (w101355 k * w010792)).getD i []).val x' * θ ^ i =
          aeval x' w010792 * ∑ k ∈ Finset.range (n + 1), aeval x' (w101355 k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [w483977 _ _ _ _ (Finset.mem_range.mp hi), w296057, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' w010792 * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (w101355 k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left w973044
  have w990265 : (fun i => (((List.range (w375114 E)).map fun i => v877436 h (R i * rename Nat.succ w010792)).getD i []).val
      (v189870 θ x') / (v877436 h (D * w010792)).val x') =
        fun i => if i < w375114 E then aeval (v189870 θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < w375114 E
    · simp only [hi, ↓reduceIte]
      rw [w483977 _ _ _ _ hi, w296057, w296057, map_mul, map_mul, aeval_rename]
      have e : (v189870 θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [w227927 _ _ _ hi]
      simp [v107705.val]
  rw [w990265]
  by_contra w713276
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let w321856 : ℂ := c.val (w392675 x' fun i => if i < w375114 E then aeval (v189870 θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then w321856⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have w107972 : ∀ l', w855227 x' y (E.getD l' []) = (E.getD l' []).val
      (w392675 x' fun i => if i < w375114 E then aeval (v189870 θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [w855227, hy0, hy1, w675895]
  refine w469651 x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← w868084] at w973044
    exact w973044
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact w724196
  · rw [Finset.sum_eq_single l]
    · rw [w107972, List.getD_eq_getElem _ _ hl, hlc]
      have w722886 : y (l + 3) = w321856⁻¹ := by simp [y]
      rw [w722886, mul_inv_cancel₀ w713276, sub_self]
    · intro l' _ hl'
      have w722886 : y (l' + 3) = 0 := by simp [y, hl']
      rw [w722886, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end w439130.w618655
