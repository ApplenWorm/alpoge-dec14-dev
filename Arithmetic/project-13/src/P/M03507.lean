import P.M04379
import P.M05209

namespace w439130.v274497.w279831
open NumberField Module IntermediateField
open w351061 (ht)

theorem w234457 {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    w439130.v447140.v804606.v818239 ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, w439130.v447140.v804606.v818239, w439130.v447140.v804606.w691142 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem w673216 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have w573381 : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [w234457, w234457, ← w573381, w439130.v447140.v804606.w926717 K L φ 2 ![x, 1]]

theorem w778093 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have w107972 : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (w673216 (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (w673216 ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [w107972]

end w439130.v274497.w279831
