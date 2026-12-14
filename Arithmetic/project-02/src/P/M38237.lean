module
public import P.M37235
public import P.M57073
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open MvPolynomial w439130.V.w618655

namespace w669770

theorem w592472 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : w854558 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, w152520, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => w152520 ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem w319717 (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.v294081 Ω) (n : ℕ) : S.w911943 D (n • P) = n • S.w911943 D P := by
  funext a
  simp only [w192698.w911943, map_nsmul, Pi.smul_apply]

theorem w181630 (S : w192698) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.w402805 o ξ) (hP : P.v753664 ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {w005195 : Fin (S.r + 1) → Ω} (ho' : S.ω.w402805 o' w005195) (hP' : (R • P).v753664 w005195) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (w005195 l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have w573381 : ∀ a, S.w911943 D (R • P) a = 0 := fun a => by
    rw [w192698.w911943, S.G.w326862 S.homogeneous a _ hP' ho']
    simp [w473788.v080867, hD]
  have hv' : ∀ a, S.ω.v080867 a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := w573381 a
    rw [w319717, Pi.smul_apply, nsmul_eq_mul, w192698.w911943, S.G.w326862 S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact w671996.w715105 D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end w669770

open w669770 in
theorem w451376 {G : ℕ → ℕ} (hT : v483322 G) (w247499 : w116109 G) (hG : w767388 G) (S : w192698)
    {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.w470033 g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (w073579 : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (w005195 : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.w470033 (G (G g)) (R • P) o' w005195 T' ∧ IsTranscendenceBasis S.E (fun t : T' => w005195 t) ∧
        ∀ l, w854558 (G g) (fun t : T => ξ t) (w005195 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have w048693 : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', w005195, ho', hP', hs⟩ := w247499 S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using w073579, hP.2.2.2⟩
  have hP'' : (R • P).v753664 w005195 := by simpa using hP'
  obtain ⟨T', w438504, w488974⟩ := S.w987890 hT.1.2.2.1 hG
    ((S.w588566 _).1 hP.2.2.1) (hcard.trans w048693) w005195 (hr.trans w048693) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => w005195 t) := (S.w588566 _).2 w438504
  refine ⟨o', w005195, T', ⟨ho', hP'', hind, w488974⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := w671996.v682046 (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have w225853 : ∀ l, D (w005195 l) = 0 := fun l =>
    w671996.w715105 D (S := Set.range fun t : T' => w005195 t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (w592472 hind (w488974 l))
  have h1 := hD none
  rw [w181630 S hP.1 hP.2.1 hb hR ho' hP'' D w225853] at h1
  simp at h1

end w387988.w430892.w736963
