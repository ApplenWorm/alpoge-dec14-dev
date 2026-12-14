module
public import P.M43139
public import P.M21724

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem w554733 (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • w939541 p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [w939541] using congrFun h 1
  | some t => simpa [w939541] using congrFun h 0

private theorem w565800 (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun w292559 : Option (ZMod p) × (ZMod p)ˣ => (w292559.2 : ZMod p) • w939541 p w292559.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun w292559 _ => ?_, fun w292559 _ w452164 _ h => ?_, fun v w573381 => ?_⟩
  · simpa using w554733 p w292559.1 w292559.2
  · obtain ⟨c, k⟩ := w292559
    obtain ⟨c', k'⟩ := w452164
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [w939541, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have w961853 : v ≠ 0 := by simpa using w573381
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact w961853 (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [w939541, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [w939541, mul_div_cancel₀ _ h0]

open Classical in
private theorem w696452 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ w316265 W}
    (he : w900482 W p e) (T : w316265 W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase w573381 (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem w013177 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ w316265 W}
    (he : w900482 W p e) (w681963 : w900482 W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), w546650 _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), w546650 _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image w681963.1.injOn]
  congr 1
  ext T
  rw [w696452 he, w696452 w681963]

open Classical in
private theorem w964332 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ w316265 W}
    (he : w900482 W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), w546650 _ p (e v) =
      ∏ c : Option (ZMod p), w546650 (W.baseChange (AlgebraicClosure F)) p
        (e (w939541 p c)) ^ (p - 1) := by
  have w472461 (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      w546650 _ p (e ((k : ZMod p) • w939541 p c)) = w546650 _ p (e (w939541 p c)) := by
    have hc : w939541 p c ≠ 0 := by simpa using w554733 p c 1
    refine w094096 _ _ p _ _ Fact.out (w472461 _ hc)
      (w472461 _ (w554733 p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := w565800 p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun w292559 => (w292559.2 : ZMod p) • w939541 p w292559.1)
    (fun w292559 _ => hb.mapsTo (Set.mem_univ w292559)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem w012216 (w703352 : w293809) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      w546650 (W.baseChange (AlgebraicClosure F)) p (e (w939541 p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', w681963, w728137⟩ := w703352 F W p hΔ hp
  rw [← w964332 he, w013177 he w681963]
  exact w728137

end w387988
