import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w916473

theorem v776495 {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk w658876 f =>
    simp only [w569116.map, w569116.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem w360944 {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : w569116 R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).v812463 co = ρ ∘ C.v812463 co :=
  rfl

theorem w011185 (cells : v174840) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : w569116 K g) (hC : C.w232148 S₀) (ρ : K →+* R') : (C.map ρ).w232148 S₀ := by
  have hm := ((cells.w930249.w814691 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem w748343 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem w485366 (cells : v174840) {K : Type} [Field K] {g : ℕ} (C D : w569116 K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.v463352 D 1 Φ) : D.v463352 C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.w930249.w700253 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end w916473

theorem w916473 : w785061 := by
  intro cells w797449 g S₀ Q co cell hg w147444 K _ _ r C C' w819823 hP w285604
  have hsK : IsUnit (small g : K) := w916473.w748343 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← w916473.w360944] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (w147444.w382262 L' (C.map ρ) (w916473.w011185 cells C w819823 ρ) z).1 hz
    obtain ⟨a, ha⟩ := w285604.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := w285604.1 a
    have w328243 : (C' a).w658876 = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).v812463 co), ?_, ?_⟩
    · refine (w147444.w382262 K C w819823 _).2 ⟨b', C' a, ?_, rfl⟩
      show C.w869807 (cell z.1) b' (C' a)
      rw [← w328243]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).v812463 co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK w819823.1 w819823.2.1).2.1
    obtain ⟨a, -⟩ := w285604.2 K (RingHom.id K) C.w658876 b D (by rw [w916473.v776495]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (w147444.w382262 K C w819823 z).1 hz
      obtain ⟨a, ha⟩ := w285604.2 K (RingHom.id K) (cell z.1) b D (by rw [w916473.v776495]; exact hS)
      exact ⟨a, by rw [← hD, ha, w916473.v776495]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := w285604.1 a
      have hcell : w147810 g (C' a).w658876 := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).w658876 ∈ Set.range cell := by
        rw [w147444.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).v812463 co), (w147444.w382262 K C w819823 _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.w869807 (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra w713276
    push Not at w713276
    obtain ⟨b, hSt, hN, -⟩ := w285604.1 a
    obtain ⟨-, hV', -, Φ, w668883, -⟩ := hSt
    have w641540 : (C' a).w839332 := (cells.w634955 K g (C' a) hg hV').2.1 hsK.ne_zero hN w713276
    have w967068 : C.w839332 := (cells.w634955 K g (C' a) hg hV').2.2.1 C _ _
      (w916473.w485366 cells C (C' a) Φ w668883) w641540
    let ι := algebraMap K (AlgebraicClosure K)
    have w697534 : (C.map ι).w839332 := (cells.w634955 K g C hg w819823.1).2.2.2 _ ι w967068
    have w913949 := w916473.w011185 cells C w819823 ι
    have hnot := (cells.w634955 _ g (C.map ι) hg w913949.1).1 w697534
    have w473837 : (C.map ι).w658876 = cell Q.base := by
      rw [w147444.cells.1]
      exact w913949.2.2.2
    have hdisc := w147444.discr (AlgebraicClosure K) (C.map ι) Q.base
      (w916473.w748343 g) w913949.1 w913949.2.2.1 w473837
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.v812463 co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [w916473.v776495] at hic
    exact hnot hic

end w439130.w705092.w541206.w676963
