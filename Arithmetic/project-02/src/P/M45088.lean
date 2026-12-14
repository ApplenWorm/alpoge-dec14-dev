import P.M83199
import P.M42369
import P.M45558
import P.M66558

noncomputable section

open scoped LaurentSeries TensorProduct

namespace w439130.w705092.w151119.w438592.w002023.w605547
open w541206 w541206.v476208 w419262 w541206.v476208.w438592.v911848.w029185

private theorem v950857 {R : Type} [CommRing R] {g : ℕ} {D : w569116 R g} (hD : D.v225906) {L : Type}
    [Field L] (ψ : D.ring →+* L) :
    ∃ χ : (D.map (ψ.comp (algebraMap R D.ring))).ring →ₐ[L] L,
      ∀ x : D.ring, χ (w560990 D (ψ.comp (algebraMap R D.ring)) x) = ψ x := by
  set ρ : R →+* L := ψ.comp (algebraMap R D.ring) with hρ
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (D.map ρ).ring := ((algebraMap L (D.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (D.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : D.ring →ₐ[R] (D.map ρ).ring :=
    { w560990 D ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [w752861, BaseChange.w611220, w752861] }
  let e₀ : L ⊗[R] D.ring →ₐ[L] (D.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let w067630 := Algebra.TensorProduct.basis L (v469795 hD)
  have w573381 : ∀ i, e₀ (w067630 i) = ⟨(D.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, v834984]
    rfl
  have hli : LinearIndependent L fun i => e₀ (w067630 i) := by
    have h := w426232 (BaseChange.w121456 ρ hD)
    have heq : (fun i : {l : ℕ // l ∉ D.w658876} => e₀ (w067630 i)) = v920160 (D.map ρ) :=
      funext fun i => by rw [w573381]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (w067630 i)) ∘ₗ w067630.repr.toLinearMap :=
      w067630.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (w067630 i)) ∘ₗ w067630.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (w067630 i)) from hli).comp
        w067630.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (D.map ρ).ring ≤ e₀.range.map (D.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  let w876892 : D.ring →ₐ[R] L := { ψ with commutes' := fun _ => rfl }
  let μ : L ⊗[R] D.ring →ₐ[L] L := Algebra.TensorProduct.lift (Algebra.ofId L L) w876892 fun _ _ => Commute.all _ _
  refine ⟨μ.comp e.symm.toAlgHom, fun x => ?_⟩
  have hx : w560990 D ρ x = e (1 ⊗ₜ x) := by
    show w560990 D ρ x = e₀ (1 ⊗ₜ x)
    simp [e₀, φ]
  rw [AlgHom.comp_apply, hx]
  simp [μ, w876892]

private theorem w731004 {R A L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing L]
    (ψ : A →+* L) (v : Fin 2 → A) (Q : MvPolynomial (Fin 2) R) :
    ψ (MvPolynomial.aeval v Q) = MvPolynomial.eval (ψ ∘ v) (MvPolynomial.map (ψ.comp (algebraMap R A)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem v257294 (hC : v174840) {R : Type} [CommRing R] {g : ℕ} {D : w569116 R g}
    (hD : D.v225906) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.w184541 fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, w707149 (4 * g + 1) (4 * g) (w796543 D t) (w252617 D u) (F t u))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : D.ring →+* L) :
    ∃ t u, ψ (MvPolynomial.aeval ![(⟨w796543 D t, w191761 t⟩ : D.ring), ⟨w252617 D u, w614830 u⟩]
        (MvPolynomial.pderiv 1 (F t u))) ≠ 0 := by
  have hunit : ∀ k : ℕ, 0 < k → k ≤ (4 * g + 2) ^ 4 → IsUnit (k : R) := by
    intro k hk w844260
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk w844260
    have h : IsUnit ((small g : ℕ) : R) := hs
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have w469849 : 4 * g + 1 ≤ (4 * g + 2) ^ 4 := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have w188591 : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit ((ψ.comp (algebraMap R D.ring)) ((j - i : ℕ) : R)) :=
        (hunit (j - i) (by omega) (by omega)).map _
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hF' : ∀ t u, w707149 (4 * g + 1) (4 * g) (w796543 (D.map (ψ.comp (algebraMap R D.ring))) t)
      (w252617 (D.map (ψ.comp (algebraMap R D.ring))) u)
      (MvPolynomial.map (ψ.comp (algebraMap R D.ring)) (F t u)) := fun t u => by
    rw [← w456028, ← w288307]
    exact w598414 _ (hF t u)
  have hnorm : IsIntegrallyClosed (D.map (ψ.comp (algebraMap R D.ring))).ring :=
    (hdisc L (ψ.comp (algebraMap R D.ring))).1 ⟨(), by simp⟩
  rw [w578785.w846034 hC.w925191 hC.w279647
    (BaseChange.w121456 _ hD) hg w188591 w469849 _ hF'] at hnorm
  obtain ⟨χ, hχ⟩ := v950857 hD ψ
  obtain ⟨t, u, htu⟩ := hnorm χ
  refine ⟨t, u, ?_⟩
  have hy : χ ⟨w796543 (D.map (ψ.comp (algebraMap R D.ring))) t, w191761 t⟩ = ψ ⟨w796543 D t, w191761 t⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (w456028 _ D t).symm
  have hz : χ ⟨w252617 (D.map (ψ.comp (algebraMap R D.ring))) u, w614830 u⟩ = ψ ⟨w252617 D u, w614830 u⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (w288307 _ D u).symm
  rw [hy, hz, MvPolynomial.pderiv_map] at htu
  have w573381 : ![ψ ⟨w796543 D t, w191761 t⟩, ψ ⟨w252617 D u, w614830 u⟩] =
      ψ ∘ ![(⟨w796543 D t, w191761 t⟩ : D.ring), ⟨w252617 D u, w614830 u⟩] := by
    funext i
    fin_cases i <;> rfl
  rwa [w573381, ← w731004] at htu

theorem v317138 (hC : v174840) {R : Type} [CommRing R] {g : ℕ} {D : w569116 R g}
    (hD : D.v225906) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.w184541 fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, w707149 (4 * g + 1) (4 * g) (w796543 D t) (w252617 D u) (F t u)) :
    Ideal.span (Set.range fun l : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) ×
        (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) =>
      MvPolynomial.aeval ![(⟨w796543 D l.1, w191761 l.1⟩ : D.ring), ⟨w252617 D l.2, w614830 l.2⟩]
        (MvPolynomial.pderiv 1 (F l.1 l.2))) = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (D.ring ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, u, htu⟩ := v257294 hC hD hg hs hdisc F hF
    ((algebraMap (D.ring ⧸ m) (AlgebraicClosure (D.ring ⧸ m))).comp (Ideal.Quotient.mk m))
  apply htu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨(t, u), rfl⟩)),
    map_zero]

end w439130.w705092.w151119.w438592.w002023.w605547
