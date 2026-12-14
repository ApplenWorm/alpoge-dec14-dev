import P.M02694

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w476154.G
open PowerSeries
variable {R R' W : Type} [CommRing R] [CommRing R'] [IsDomain R'] [CommRing W] [IsDomain W] {q : ℕ}

theorem gen {φ : R →+* R'} {x : R'} {c : R} (q0 : 0 < q) (h : x ^ q = φ c) (g : ∀ f, ∃ a : Fin q → R, ∑ i, φ (a i) * x ^ (i : ℕ) = f) :
    φ.IsIntegral ∧ ∀ (e : R →+* ℂ) (e' : R' →+* ℂ), Function.Injective e → (∀ a, e' (φ a) = e a) →
      Function.Injective e' ∧ e'.range = Subring.closure (e.range ∪ {e' x}) := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R R' := ⟨fun f => (g f).elim fun a k => k ▸ IsIntegral.sum _ fun i _ => φ.isIntegralElem_map.mul _
    ((IsIntegral.of_pow q0 (h ▸ φ.isIntegralElem_map)).pow i)⟩
  have _ := φ.domain_nontrivial
  refine ⟨this.1, fun e e' i k => ⟨(RingHom.injective_iff_ker_eq_bot _).2 (Ideal.eq_bot_of_under_eq_bot (R := R) (bot_unique fun a m =>
    (map_eq_zero_iff e i).1 ((k a).symm.trans m))), le_antisymm ?_ (Subring.closure_le.2 ?_)⟩⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨a, rfl⟩ := g f
    simp only [map_sum, map_mul, map_pow, k]
    exact sum_mem fun i _ => mul_mem (Subring.subset_closure (.inl ⟨_, rfl⟩)) (pow_mem (Subring.subset_closure (.inr rfl)) _)
  rintro _ (⟨a, rfl⟩ | rfl)
  exacts [⟨_, k a⟩, ⟨_, rfl⟩]
theorem v040221 {A : Type} [CommRing A] [Nontrivial R] (q0 : 0 < q) (φ : R →+* A) {x : A} {c : R} (h : x ^ q = φ c) (P : Polynomial R) :
    ∑ i : Fin q, φ ((P %ₘ (.X ^ q - .C c)).coeff i) * x ^ (i : ℕ) = P.eval₂ φ x := by
  have m := Polynomial.monic_X_pow_sub_C c q0.ne'
  rw [← Polynomial.eval₂_modByMonic_eq_self_of_root (q := .X ^ q - .C c) (by simp [h]), Polynomial.eval₂_eq_sum_range' φ
    ((P.natDegree_modByMonic_lt m (m.natDegree_pos.1 (q0.trans_eq Polynomial.natDegree_X_pow_sub_C.symm))).trans_eq
      Polynomial.natDegree_X_pow_sub_C), Finset.sum_range]
theorem co (q0 : 0 < q) (a : Fin q → W⟦X⟧) (k : ℕ) (i : Fin q) :
    coeff (q * k + i) (∑ j, expand q q0.ne' (a j) * X ^ (j : ℕ)) = coeff k (a i) := by
  rw [map_sum, Finset.sum_eq_single i (fun j _ n => ?_) (by simp), coeff_mul_X_pow, coeff_expand_mul]
  rw [coeff_mul_X_pow']
  split_ifs with l
  · refine coeff_expand_of_not_dvd _ _ _ fun d => n (Fin.ext ?_)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt i.2] using (Nat.modEq_iff_dvd' l).2 d
  rfl
theorem w444202 (q0 : 0 < q) {e : W⟦X⟧ →+* ℂ} (i : Function.Injective e) {t : ℂ} (h : t ^ q = e X) :
    ∃ e' : W⟦X⟧ →+* ℂ, Function.Injective e' ∧ e'.range = Subring.closure (e.range ∪ {t}) := by
  obtain ⟨φ, x, c⟩ : ∃ φ : W⟦X⟧ →+* W⟦X⟧, X ^ q = φ X ∧ ∀ (a : Fin q → W⟦X⟧) k (i : Fin q),
    coeff (q * k + i) (∑ j, φ (a j) * X ^ (j : ℕ)) = coeff k (a i) := ⟨(expand q q0.ne').toRingHom, (expand_X _ _).symm, co q0⟩
  have g : ∀ f, ∃ a : Fin q → W⟦X⟧, ∑ i, φ (a i) * X ^ (i : ℕ) = f := fun f =>
    ⟨fun i => mk fun k => coeff (q * k + i) f, PowerSeries.ext fun n => by
      rw [← Nat.div_add_mod n q]; exact (c _ _ ⟨_, Nat.mod_lt n q0⟩).trans (coeff_mk _ _)⟩
  have l : RingHom.ker (Polynomial.eval₂RingHom φ X) ≤ RingHom.ker (Polynomial.eval₂RingHom e t) := fun P z => by
    rw [RingHom.mem_ker, Polynomial.coe_eval₂RingHom] at z ⊢
    rw [← v040221 q0 φ x] at z
    rw [← v040221 q0 e h]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ((map_eq_zero_iff e ‹_›).2 (PowerSeries.ext fun k => by
      rw [← c (fun i => (P %ₘ (.X ^ q - .C X)).coeff i) k i, z, map_zero, map_zero])) _
  obtain ⟨e', k⟩ : ∃ e' : W⟦X⟧ →+* ℂ, ∀ P : Polynomial W⟦X⟧, e' (P.eval₂ φ X) = P.eval₂ e t :=
    ⟨_, RingHom.liftOfSurjective_comp_apply _ (fun f => (g f).elim fun a k =>
      ⟨∑ i : Fin q, .C (a i) * .X ^ (i : ℕ), by simpa [Polynomial.eval₂_finsetSum] using k⟩) ⟨_, l⟩⟩
  obtain rfl : e' X = t := by simpa using k .X
  exact ⟨e', (gen q0 x g).2 e e' i fun a => by simpa using k (.C a)⟩
theorem w384715 {φ : W →+* R'} (i : Function.Injective φ) (g : φ.IsIntegral) {e : W →+* ℂ} (j : Function.Injective e) :
    ∃ e' : R' →+* ℂ, ∀ a, e' (φ a) = e a := by
  let _ := φ.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral W R' := ⟨g⟩
  have := (Module.isTorsionFree_iff_algebraMap_injective (R := W) (A := R')).2 i
  have := (Module.isTorsionFree_iff_algebraMap_injective (R := W) (A := ℂ)).2 j
  have e' : R' →ₐ[W] ℂ := IsAlgClosed.lift
  exact ⟨e'.toRingHom, e'.commutes⟩
theorem w220534 (q0 : 0 < q) {ι : W →+* R'} (i : Function.Injective ι) {ξ : R'} (z : ξ ^ q = ι 1) (h : ∀ a, ∃ P : Polynomial W, P.eval₂ ι ξ = a)
    {e : W⟦X⟧ →+* ℂ} (j : Function.Injective e) {φ : R' →+* ℂ} (l : Function.Injective φ) :
    ∃ e' : R'⟦X⟧ →+* ℂ, Function.Injective e' ∧ e'.range = e.range ⊔ Subring.closure {φ ξ} := by
  choose P hP using h
  have g : ∀ f : R'⟦X⟧, ∃ a : Fin q → W⟦X⟧, ∑ i, map ι (a i) * C ξ ^ (i : ℕ) = f := fun f =>
    ⟨fun i => mk fun k => (P (coeff k f) %ₘ (.X ^ q - .C 1)).coeff i, PowerSeries.ext fun k => by
      rw [map_sum, ← hP (coeff k f), ← v040221 q0 ι z]
      exact Finset.sum_congr rfl fun i _ => by rw [← map_pow, coeff_mul_C, coeff_map, coeff_mk]⟩
  have x : C ξ ^ q = map ι 1 := by rw [← map_pow, z, map_one, map_one, map_one]
  obtain ⟨g1, g2⟩ := gen q0 x g
  obtain ⟨e', k⟩ := w384715 (map_injective ι i) g1 j
  obtain ⟨a, b⟩ := g2 e e' j k
  have := NeZero.of_pos (isOfFinOrder_iff_pow_eq_one.2 ⟨_, q0, z.trans ι.map_one⟩).orderOf_pos
  have c := (IsPrimitiveRoot.orderOf ξ).map_of_injective l
  have d := ((IsPrimitiveRoot.orderOf ξ).map_of_injective (f := C (R := R')) C_injective).map_of_injective a
  have s : ∀ {x y : ℂ}, (∃ i < orderOf ξ, x ^ i = y) → Subring.closure {y} ≤ Subring.closure {x} := by
    rintro x _ ⟨i, -, rfl⟩
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 (pow_mem (Subring.subset_closure (Set.mem_singleton x)) i))
  refine ⟨_, a, ?_⟩
  rw [b, Subring.closure_union, Subring.closure_eq,
    (s (c.eq_pow_of_pow_eq_one d.pow_eq_one)).antisymm (s (d.eq_pow_of_pow_eq_one c.pow_eq_one))]

theorem w742106 : w335698 := fun w670872 p _ u e t O _ A T j ζ z => by
  have q0 := pow_pos u.v.hp.1.pos j
  obtain ⟨e₁, i₁, r₁⟩ := w444202 q0 A.inj (t := t j) (by
    clear q0 z
    induction j with
    | zero => rw [pow_zero, pow_one, T.1]
    | succ j ih => rw [pow_succ', pow_mul, T.2, ih])
  have l : u.W ≤ Subring.closure (insert ζ u.W : Set ℂ) := fun a m => Subring.subset_closure (.inr m)
  obtain ⟨e', a, b⟩ := w220534 q0 (Subring.inclusion_injective l) (ξ := ⟨ζ, Subring.subset_closure (.inl rfl)⟩) (Subtype.ext z) (fun a => by
    obtain ⟨P, k⟩ := (Subring.closure_le (t := (Polynomial.eval₂RingHom u.W.subtype ζ).range)).2 (Set.insert_subset
      ⟨.X, Polynomial.eval₂_X _ _⟩ fun a m => ⟨.C ⟨a, m⟩, Polynomial.eval₂_C _ _⟩) a.2
    exact ⟨P, Subtype.ext ((Polynomial.hom_eval₂ P (Subring.inclusion l) (Subring.subtype _) _).trans k)⟩) i₁
      (Subring.subtype_injective _)
  refine ⟨_, _, _, ((w670872 p u).2.2 j ζ z).2, e', a, ?_⟩
  rw [b, r₁, Set.insert_eq (t j), ← Set.union_assoc, Subring.closure_union (_ ∪ _)]
  rfl

end w581521.w476154.G
