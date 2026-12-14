import P.M51818
import P.M88476
set_option autoImplicit false

namespace w675311.K
open Matrix Set Module Submodule w672972

theorem w643677 : v349236 → w647463 → v265390 → v651840 := fun _ dl ex E L E' _ _ _ _ _ _ _ _ A => by
  classical
  have : ∀ p, ∃ e : E' →+* L, ∀ x, e (algebraMap E E' x) = A.e p x := fun p => by
    letI := (A.e p).toAlgebra
    exact ⟨(IsAlgClosed.lift : E' →ₐ[E] L), (IsAlgClosed.lift : E' →ₐ[E] L).commutes⟩
  choose e he using this
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  have h1 : ∀ (q : A.P × Gal(E'/E)) x, e q.1 (q.2 (algebraMap E E' x)) = A.e q.1 x := fun q x => by rw [q.2.commutes, he]
  have fin : ∀ x, {q : A.P × Gal(E'/E) | 1 < A.v q.1 (e q.1 (q.2 x))}.Finite := fun x => by
    refine ((((minpoly E x).support.finite_toSet.biUnion fun i _ => A.fin ((minpoly E x).coeff i))).prod finite_univ).subset fun q u => ⟨by_contra fun n => ?_, trivial⟩
    refine not_le.2 u (v485831 (A.w173738 q.1) ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := E) x)).map (A.e q.1)) (fun i => ?_) ?_)
    · rw [Polynomial.coeff_map]
      refine not_lt.1 fun w => n (mem_biUnion (Finset.mem_coe.2 (Polynomial.mem_support_iff.2 fun z => ?_)) w)
      rw [z, map_zero, map_zero] at w
      exact not_lt.2 zero_le_one w
    · rw [Polynomial.eval_map, show A.e q.1 = (e q.1).comp (algebraMap E E') from RingHom.ext fun y => (he q.1 y).symm, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero, map_zero]
  let A' : w613573 E' L := ⟨A.P × Gal(E'/E), fun q => (e q.1).comp q.2, fun q => A.v q.1, fun q => A.w173738 q.1, fun q => A.nat q.1, fin, fun x x0 => by
    have n : ∀ q : A.P × Gal(E'/E), 0 < A.v q.1 (e q.1 (q.2 x)) := fun q => (A.v q.1).pos (by simpa using x0)
    refine (finsum_curry (fun q : A.P × Gal(E'/E) => Real.log (A.v q.1 (e q.1 (q.2 x)))) (((fin x).union (fin x⁻¹)).subset fun q u => ?_)).trans
      ((finsum_congr fun p => ?_).trans (A.prod _ (Algebra.norm_ne_zero_iff.2 x0)))
    · rcases lt_trichotomy 1 (A.v q.1 (e q.1 (q.2 x))) with w | w | w
      · exact .inl w
      · exact absurd ((congrArg Real.log w.symm).trans Real.log_one) u
      · refine .inr (show 1 < A.v q.1 (e q.1 (q.2 x⁻¹)) from ?_)
        rw [map_inv₀, map_inv₀, map_inv₀]
        exact (one_lt_inv₀ (n q)).2 w
    · rw [finsum_eq_sum_of_fintype, ← he, Algebra.norm_eq_prod_automorphisms, map_prod, map_prod, Real.log_prod fun σ _ => (n (p, σ)).ne']⟩
  refine ⟨A', Prod.fst, Fintype.card Gal(E'/E), Fintype.card_pos, fun ι _ _ g b => ?_⟩
  have b' : w651999 A' (g ∘ Prod.fst) := ⟨fun q => b.1 q.1, (b.2.prod finite_univ).subset fun q u => ⟨u, trivial⟩⟩
  refine ⟨b', fun T a H s S l z => ?_, fun m x _ => ?_⟩
  swap
  · rw [w673750, w673750, mul_neg, ← v208596]
    exact congrArg _ (finsum_congr fun q => congrArg (fun y => Real.log (⨆ I, A.v q.1 (v089970 (g q.1) y I))) (funext fun I => h1 q (x I)))
  obtain ⟨δ, ⟨B, d1⟩, d2, d3⟩ := dl E' L ι A' _ b'
  let W : Submodule E' (ι → E') := Submodule.pi Tᶜ fun _ => ⊥
  have w : ∀ {s} (S : Matrix ι (Fin s) E'), span E' (range Sᵀ) ≤ W ↔ ∀ i ∉ T, S i = 0 := fun S =>
    ⟨fun u i n => funext fun j => u (subset_span ⟨j, rfl⟩) i n, fun u => span_le.2 (range_subset_iff.2 fun j i n => congrFun (u i n) j)⟩
  generalize hc : (Fintype.card Gal(E'/E) : ℝ) = c
  obtain ⟨N, ε, ε0, n⟩ := ex E' W (fun U => δ (U.map W.subtype) - c * a * finrank E' (U.map W.subtype)) ⟨B + |c * a| * finrank E' (ι → E'), forall_mem_range.2 fun U => by
    have := mul_le_mul (neg_le_abs (c * a)) (Nat.cast_le.2 (U.map W.subtype).finrank_le) (Nat.cast_nonneg (α := ℝ) _) (abs_nonneg _)
    linarith [d1 ⟨U.map W.subtype, rfl⟩]⟩ fun U U' => by
    have := congrArg (fun n : ℕ => c * a * n) (finrank_sup_add_finrank_inf_eq (U.map W.subtype) (U'.map W.subtype))
    simp only [Nat.cast_add, mul_add] at this
    rw [Submodule.map_sup, Submodule.map_inf _ W.injective_subtype]
    linarith [d2 (U.map W.subtype) (U'.map W.subtype)]
  obtain ⟨f, S', o, sp⟩ := w897455 (N.map W.subtype)
  have z' := (w S').1 (sp.trans_le (W.map_subtype_le N))
  have k : ∀ {s} (S : Matrix ι (Fin s) E'), LinearIndependent E' Sᵀ → (∀ i ∉ T, S i = 0) → v957260 A' (g ∘ Prod.fst) S - c * a * s ≤ v957260 A' (g ∘ Prod.fst) S' - c * a * finrank E' (N.map W.subtype) ∧
      (v957260 A' (g ∘ Prod.fst) S - c * a * s = v957260 A' (g ∘ Prod.fst) S' - c * a * finrank E' (N.map W.subtype) → span E' (range Sᵀ) ≤ span E' (range S'ᵀ)) := fun S l z => by
    have m : ((span E' (range Sᵀ)).comap W.subtype).map W.subtype = span E' (range Sᵀ) := (map_comap_subtype _ _).trans (inf_eq_right.2 ((w S).2 z))
    have := n ((span E' (range Sᵀ)).comap W.subtype)
    beta_reduce at this
    rw [m, finrank_span_eq_card l, Fintype.card_fin] at this
    rw [(d3 _ S l).1, (d3 _ S' (v430934 o)).1, sp]
    exact ⟨this.1, fun q => m.ge.trans (map_mono (by_contra fun u => by linarith [this.2 u]))⟩
  have fx : ∀ i j, ∃ y, algebraMap E E' y = S' i j := fun i j => (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun τ => by
    have o' : (S'.map τ).submatrix f id = 1 := by rw [submatrix_map, o, Matrix.map_one _ (map_zero τ) (map_one τ)]
    refine congrFun (congrFun (w118672 o o' ((k _ (v430934 o') fun i n => funext fun j => (congrArg τ (congrFun (z' i n) j)).trans (map_zero τ)).2 (congrArg (- · - _) ?_))) i) j
    exact finsum_comp_equiv ((Equiv.refl A.P).prodCongr (Equiv.mulRight τ)) (f := fun q => Real.log (w225675 (A.v q.1) (g q.1 * S'.map (A'.e q))))
  choose S₀ e₀ using fx
  have i := (algebraMap E E').injective
  have := H _ (of S₀) (v430934 (f := f) (Matrix.ext fun r t => i ((e₀ _ _).trans ((congrFun (congrFun o r) t).trans (by simp [one_apply]))))) fun r n => funext fun t =>
    i ((e₀ r t).trans ((congrFun (z' r n) t).trans (map_zero _).symm))
  have q : v957260 A' (g ∘ Prod.fst) S' = c * v957260 A g (of S₀) := by
    rw [v957260, v957260, mul_neg, ← hc, ← v208596]
    exact congrArg _ (finsum_congr fun q => congrArg (fun y => Real.log (w225675 (A.v q.1) (g q.1 * y))) (Matrix.ext fun r t => (congrArg (A'.e q) (e₀ r t).symm).trans (h1 q _)))
  have := mul_le_mul_of_nonneg_left this (hc ▸ Nat.cast_nonneg _ : 0 ≤ c)
  linarith [(k S l z).1]

end w675311.K
