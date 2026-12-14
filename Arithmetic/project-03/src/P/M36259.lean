import P.M00775

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

section
variable {d n : ℕ}

private theorem w923489 (l : Fin d) : Function.Injective (w520191 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, w573381⟩ h
  have hj : j = j' := congrArg (fun v : v973332 (w158898 d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem w782016 (l : Fin d) (b : v174850 (w158898 d n)) :
    Function.Injective fun I : v174850 (w158898 1 n) => b + mapDomain (w520191 l) I :=
  (add_right_injective b).comp (mapDomain_injective (w923489 l))

private theorem w969625 {l : Fin d} (I : v174850 (w158898 1 n)) {v : v973332 (w158898 d n)} (w573381 : v.1.1 ≠ l) :
    mapDomain (w520191 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => w573381 (hu ▸ rfl)

private theorem w966053 {l : Fin d} {e b : v174850 (w158898 d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : v174850 (w158898 1 n)} :
    e + mapDomain (w520191 l) J = b + mapDomain (w520191 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : v174850 (w158898 d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (w520191 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have w513829 : J = I := by
    ext u
    have := DFunLike.congr_fun h (w520191 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (w923489 l)] using this
  subst w513829
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem w507943 {K : Type} [Field K] {l : Fin d} {e b : v174850 (w158898 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : v129527 K (w158898 1 n))
    (I : v174850 (w158898 1 n)) :
    (monomial e r * rename (w520191 l) R).coeff (b + mapDomain (w520191 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    w966053 he hb]
  by_cases w758808 : e = b
  · simp only [w758808, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [w758808]

private theorem w154706 (l : Fin d) (a : v174850 (w158898 d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (w520191 l) (comapDomain (w520191 l) a (w923489 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases w573381 : v.1.1 = l
  · let u : v973332 (w158898 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : w520191 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at w573381
      subst w573381
      rfl
    simp only [w573381, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (w923489 l), comapDomain_apply]
  · simp only [w573381, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [w969625 _ w573381, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem w168667 {l : Fin d} (z : ℤ) {v : v973332 (w158898 d n)} (w573381 : v.1.1 ≠ l) :
    v159054 _ K (w664217 p K (Pi.single l z)) (X v) = X v := by
  rw [v159054, w695311, Pi.add_apply, w300491.w117707, w664217, Pi.single_eq_of_ne w573381, Int.cast_zero, zero_add, w317477,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem w650429 {l : Fin d} (z : ℤ) {e : v174850 (w158898 d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : v159054 _ K (w664217 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v w573381 => by rw [map_pow, w168667 z (he v w573381)]

private theorem w718232 (l : Fin d) (z : ℤ) (R : v129527 K (w158898 1 n)) :
    v159054 _ K (w664217 p K (Pi.single l z)) (rename (w520191 l) R) =
      rename (w520191 l) (v159054 _ K (w664217 p K fun _ => z) R) := by
  have key : (v159054 (w158898 d n) K (w664217 p K (Pi.single l z))).comp (rename (w520191 (n := n) l)) =
      (rename (w520191 (n := n) l)).comp (v159054 (w158898 1 n) K (w664217 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, v159054, v159054, w695311, w695311]
    have hw : WittVector.map (rename (w520191 (n := n) l) : v129527 K (w158898 1 n) →ₐ[K] v129527 K (w158898 d n)).toRingHom
        ((w300491.map (C : K →+* v129527 K (w158898 1 n)) (w664217 p K fun _ => z) + w317477 p (w158898 1 n) K : w300491 p (Fin 1) _) u.1.1) =
        (w300491.map (C : K →+* v129527 K (w158898 d n)) (w664217 p K (Pi.single l z)) + w317477 p (w158898 d n) K : w300491 p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, w300491.w117707, w300491.w117707, w664217, w664217, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, w317477, w317477, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (w520191 l) _
      · exact map_zero (rename (w520191 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem w640534 : w289575 := by
  intro p _ K _ d n l b hb
  let c : v129527 K (w158898 d n) →ₗ[K] v129527 K (w158898 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : v174850 (w158898 1 n) => b + mapDomain (w520191 l) I) (w782016 l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : v174850 (w158898 d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : v129527 K (w158898 1 n)),
      c (monomial e r * rename (w520191 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (w520191 l) R).coeff (b + mapDomain (w520191 l) I) = _
    rw [w507943 he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := w154706 l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v w573381
      rw [support_filter, Finset.mem_filter] at w573381
      exact w573381.2
    have w295639 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (w520191 l) (monomial (comapDomain (w520191 l) a (w923489 l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [w295639, map_mul, w650429 z hoff, w718232, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end w439130.w846084
