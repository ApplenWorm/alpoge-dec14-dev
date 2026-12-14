import P.M57343

noncomputable section
namespace w439130.v240138.w334035
open IntermediateField w285463 w705092 w563048.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [w523590 k M]

theorem w466619 (h : v240138.v251379) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : v921748 k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, w610376]
  exact Iff.rfl

theorem w524586 (h : v240138.v251379) {t : M} (ht : Transcendental k t) (m : ℕ) :
    w146028 k t m = w169090 (m • (w269440 k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, w466619 h ht, w466619 h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    w459524, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, w788797 t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem w858492 (h : v240138.v251379) {g : ℕ} (hg : w782387 k M g) : w563048.V.w236986 k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (w269440 k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, w674317 ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (w269440 k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [w524586 h ht] at h1
  rw [hd, v750528] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem w018588 [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : w285463 E) :
    ∃ (C' : w285463 E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.v294081 → C'.v294081), v624124 p ∧
      C'.w236986 = C.w236986 ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.v903378} = {(e x).v903378}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = w461946 (e x).v903378 ↔ ∀ f, i f ∈ O ↔ f ∈ w461946 x.v903378) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := w842758 E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := w049560.w038380 E E' C C' p hp
  obtain ⟨-, u, hu⟩ := w049560.w878208 E C
  obtain ⟨-, v, w573381⟩ := w049560.w878208 E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).v903378 = x.v903378 := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = w461946 y := by rw [← (w573381 y).1, hy]
    have b : p y = x.v903378 := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).v903378 from (he x).le b]

def w779844 [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.v265048 E m) {C' : w285463 E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.v294081 → C'.v294081) (hp : v624124 p)
    (he : ∀ x, p ⁻¹' {x.v903378} = {(e x).v903378}) : P.v265048 E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).v903378 = τ.x.v903378 from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((w049560.w224769 E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).v903378 = x.v903378 := fun x => (he x).ge rfl
    change (τ.y j).v903378 = (τ.y j').v903378
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.v903378) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem w718779 {k : Type} [Field k] [IsAlgClosed k] (C : w285463 k) [w523590 k C.field] : ∃ y : C.v294081 →
    v921748 k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = w461946 x.v903378 := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := w395860 k C
  have : ∀ x, ∃ P : v921748 k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => w336342 _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (v120212 _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end w439130.v240138.w334035
