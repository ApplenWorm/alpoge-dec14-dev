import P.M83913
import P.M81413
import P.M61021
import P.M42369
import P.M76226
import P.M45558
import P.M13634

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

open w419262



private theorem w409726 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem w726716 {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, w409726 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, w409726 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have w573381 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, w573381]
  have w573381 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, w573381]
  rfl

theorem w511485 : w564505 := by
  intro hS hSR w833363 R _ _ g C hg w740289 hC
  set N := (4 * g + 2) ^ 4 with w902749
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk w844260
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk w844260
    have h : IsUnit ((small g : ℕ) : R) := w740289
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have w469849 : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) w469849
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, w707149 (4 * g + 1) (4 * g) (w796543 C t) (w252617 C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (w919705 hC t)
      (w618002 hC u)).2.2.2 g C inferInstance hC (w191761 t) (w614830 u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![w796543 C l.1, w252617 C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with w134855
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    w806388 _ _ (w409726 _ (w191761 l.1) (w614830 l.2) _)
  have hm := w148011 (by omega) hu (w919705 hC 0) (w618002 hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := w846084.w554209 hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.w121456 ρ hC
  have w188591 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit (ρ ((j - i : ℕ) : R)) := (hunit _ (by omega) (by omega)).map ρ
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have : Algebra.FiniteType L (C.map ρ).ring := by
    refine (Subalgebra.fg_iff_finiteType (C.map ρ).ring).1 ⟨((Set.finite_Iic (4 * g + 1)).image (C.map ρ).f).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← w882896.w816360 hC']
  have hF' : ∀ t u, w707149 (4 * g + 1) (4 * g) (w796543 (C.map ρ) t) (w252617 (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← w456028, ← w288307]
    exact w598414 ρ (hF t u)
  rw [hδ L ρ, w295382.w872562 (L := L),
    w578785.w846034 hSR w833363 hC' hg w188591 w469849 _ hF']
  refine forall_congr' fun χ => ?_
  have w254538 : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![w796543 (C.map ρ) l.1, w252617 (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [w134855, BaseChange.v916809, w731004, w456028, w288307, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.w843667 ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨w796543 (C.map ρ) l.1, w191761 l.1⟩, χ ⟨w252617 (C.map ρ) l.2, w614830 l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := w409726 (C.map ρ).ring (w191761 l.1) (w614830 l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.w843667 ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [w254538 l, w075639]
      rfl
    rw [h1, map_mul, AlgHom.commutes, w726716]
    rfl
  have w713276 : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, w713276, false_or, Prod.exists]

end w439130.w705092.w541206.v476208
