import Mathlib
set_option autoImplicit false
noncomputable section
namespace w675311.G.w420902
open Polynomial

theorem w219048 {S R : Type} [CommRing S] [Field R] (f : S →+* R) (hf : Function.Injective f) (p : Ideal S) [p.IsPrime] :
    ∃ O : ValuationSubring R, ∀ s, f s ∈ O ∧ (O.valuation (f s) < 1 ↔ s ∈ p) := by
  let g : Localization.AtPrime p →+* R := IsLocalization.lift (M := p.primeCompl) (g := f) fun y =>
    IsUnit.mk0 _ fun h => y.2 (by rw [hf (h.trans f.map_zero.symm)]; exact p.zero_mem)
  obtain ⟨O, h, l⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨O, fun s => ?_⟩
  have e : g (algebraMap S _ s) = f s := IsLocalization.lift_eq _ s
  refine ⟨e ▸ h _, ?_⟩
  rw [← e, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p s]
  refine (O.valuation_lt_one_iff ⟨g (algebraMap S _ s), h _⟩).symm.trans ?_
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff (g.codRestrict O.toSubring h) _)

theorem int {B R : Type} [CommRing B] [Field R] [Algebra B R] {a : R} (h : IsIntegral B a) (O : ValuationSubring R)
    (o : ∀ b, algebraMap B R b ∈ O) : a ∈ O := by
  let _ : Algebra B O := ((algebraMap B R).codRestrict O o).toAlgebra
  have : IsScalarTower B O R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := O))
  exact z.2

theorem v144078 {B S : Type} [CommRing B] [CommRing S] [Algebra B S] (I : Ideal S) (s : S)
    (h : ∀ p : Ideal S, p.IsPrime → I ≤ p → ∃ P : B[X], P.Monic ∧ aeval s P ∈ p) : IsIntegral B (Ideal.Quotient.mk I s) := by
  by_contra n
  let M : Submonoid S :=
    { carrier := {t | ∃ P : B[X], P.Monic ∧ aeval s P = t}
      one_mem' := ⟨1, monic_one, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨P, a, rfl⟩ ⟨Q, b, rfl⟩
        exact ⟨P * Q, a.mul b, map_mul _ _ _⟩ }
  obtain ⟨p, hp, le, d⟩ := I.exists_le_prime_disjoint M (Set.disjoint_left.2 (by
    rintro _ m ⟨P, a, rfl⟩
    refine n ⟨P, a, ?_⟩
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ B I) s P).trans (Ideal.Quotient.eq_zero_iff_mem.2 m)))
  obtain ⟨P, a, m⟩ := h p hp le
  exact Set.disjoint_left.1 d m ⟨P, a, rfl⟩

theorem v044035 {B R : Type} [CommRing B] [Field R] [Algebra B R] {N : ℕ} (O : ValuationSubring R) (y : Fin N → R)
    (dom : ∀ a : B, algebraMap B R a ∈ O) (hy : ∀ j, y j ∈ O)
    (H : ∀ O' : ValuationSubring R, (∀ a : B, algebraMap B R a ∈ O' ∧
      (O.valuation (algebraMap B R a) < 1 → O'.valuation (algebraMap B R a) < 1)) → (∀ j, y j ∈ O') →
        ∀ j, ∃ P : B[X], P.Monic ∧ O'.valuation (aeval (y j) P) < 1) :
    ∃ r : R, O.valuation r = 1 ∧ IsIntegral B r ∧ ∀ j, ∃ m, IsIntegral B (r ^ m * y j) := by
  let S := Algebra.adjoin B (Set.range y)
  have hS : ∀ s ∈ S, s ∈ O := fun s m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact hy j
    | algebraMap r => exact dom r
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  let φ : S →+* O := S.val.toRingHom.codRestrict O fun s => hS s.1 s.2
  let q : Ideal S := (IsLocalRing.maximalIdeal O).comap φ
  have hq : ∀ s : S, s ∈ q ↔ O.valuation s.1 < 1 := fun s => O.valuation_lt_one_iff (φ s)
  have w785716 : Algebra.FiniteType B S := Algebra.FiniteType.adjoin_of_finite (Set.finite_range y)
  have w258636 : ∀ j, y j ∈ S := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let I : Ideal S := (q.under B).map (algebraMap B S)
  have it : ∀ s (m : s ∈ S), IsIntegral B (Ideal.Quotient.mk I ⟨s, m⟩) := fun s m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      obtain ⟨j, rfl⟩ := m
      refine v144078 I _ fun p hp le => ?_
      obtain ⟨O', c⟩ := w219048 S.val.toRingHom Subtype.val_injective p
      obtain ⟨P, a, b⟩ := H O' (fun a => ⟨(c (algebraMap B S a)).1, fun k => (c (algebraMap B S a)).2.2
        (le (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((hq _).2 k))))⟩) (fun j => (c ⟨y j, w258636 j⟩).1) j
      refine ⟨P, a, (c _).2.1 ?_⟩
      exact (congrArg (fun t => O'.valuation t < 1) (aeval_algHom_apply S.val ⟨y j, w258636 j⟩ P)).mp b
    | algebraMap r => exact isIntegral_algebraMap
    | add x y _ _ a b => exact a.add b
    | mul x y _ _ a b => exact a.mul b
  have : Algebra.IsIntegral B (S ⧸ I) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun s => it s.1 s.2⟩
  have : Module.Finite B (S ⧸ I) := Algebra.IsIntegral.finite
  have : Algebra.WeaklyQuasiFiniteAt B q := inferInstanceAs (Algebra.QuasiFinite B (Localization _))
  obtain ⟨r, a, b, c⟩ := Algebra.zariskisMainProperty_iff.1
    (Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt (R := B) q)
  refine ⟨r.1, ((O.valuation_le_one_iff _).2 (hS _ r.2)).eq_of_not_lt fun k => a ((hq r).2 k), b.map S.val, fun j => ?_⟩
  exact (c ⟨y j, w258636 j⟩).imp fun m k => k.map S.val

theorem fin {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R)
    (O : ValuationSubring R) (y : Fin N → R) (dom : ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B))
    (w225675 : ∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') → a ∈ B) (hy : ∀ j, y j ∈ O)
    (H : ∀ O' : ValuationSubring R, (∀ a ∈ B, a ∈ O' ∧ (O'.valuation a = 1 → a⁻¹ ∈ B)) → (∀ j, y j ∈ O') →
      ∀ j, ∃ P : Polynomial B, P.Monic ∧ O'.valuation (aeval (y j) P) < 1) (j : Fin N) : y j ∈ B := by
  have ib : ∀ a : R, IsIntegral B a → a ∈ B := fun a h => w225675 a fun O' o => int h O' fun b => o b.2
  obtain ⟨r, a, b, c⟩ := v044035 (B := B) O y (fun a => (dom a.1 a.2).1) hy fun O' h => H O' fun a m =>
    ⟨(h ⟨a, m⟩).1, fun e => (dom a m).2 (((O.valuation_le_one_iff _).2 (dom a m).1).eq_of_not_lt fun k =>
      ((h ⟨a, m⟩).2 k).ne e)⟩
  obtain ⟨m, c⟩ := c j
  have w575353 : r ≠ 0 := fun z => by rw [z, map_zero] at a; exact zero_ne_one a
  have := mul_mem (pow_mem ((dom r (ib r b)).2 a) m) (ib _ c)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ w575353, one_pow, one_mul] at this

end w675311.G.w420902
