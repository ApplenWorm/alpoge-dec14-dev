module

public import P.M36190
public import P.M19482
public import P.M72554

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w827218

open MvPolynomial w439130.V.w618655
open scoped IntermediateField.algebraAdjoinAdjoin

private theorem w553571 (E : w198150) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (X : L)
    (hX : Transcendental E.K X) :
    AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim X fun i => algebraMap E.K L (E.y i)) := by
  have hy : AlgebraicIndependent ℚ (fun i => algebraMap E.K L (E.y i)) :=
    E.indep.map' (f := IsScalarTower.toAlgHom ℚ E.K L) (algebraMap E.K L).injective
  refine AlgebraicIndependent.option_iff.mpr ⟨hy, fun halg => hX ?_⟩
  obtain ⟨p, hp0, hpX⟩ := halg
  have hle : Algebra.adjoin ℚ (Set.range fun i => algebraMap E.K L (E.y i)) ≤
      (IsScalarTower.toAlgHom ℚ E.K L).range :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨E.y i, rfl⟩)
  have hlift : p.map (algebraMap _ L) ∈ Polynomial.lifts (algebraMap E.K L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨k, hk⟩ := hle (p.coeff n).2
    exact ⟨k, hk⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hlift
  refine ⟨q, fun h0 => hp0 ?_, ?_⟩
  · rw [h0, Polynomial.map_zero] at hq
    exact Polynomial.map_injective (algebraMap _ L) (fun a b h => Subtype.ext h)
      (by rw [← hq, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpX

private theorem w803655 {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {g : ℕ} {y : τ → K}
    {x : K} (h : w854558 g y x) : w854558 g (fun i => φ (y i)) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hf : (fun o : Option τ => o.elim (φ x) fun i => φ (y i)) = fun o => φ.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hf, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem v816072 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L) (x : L) :
    x ∈ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) ↔ x ∈ algebraicClosure (gen t) L := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    mem_algebraicClosure_iff, ← IntermediateField.isAlgebraic_adjoin_iff]

private theorem w364274 {L τ : Type} [Field L] [CharZero L] {r g : ℕ} (t : Fin r → L) (y : τ → L)
    (hyi : AlgebraicIndependent ℚ y) (hy : ∀ i, y i ∈ algebraicClosure (gen t) L) {x : L}
    (hx : w854558 g y x) : x ∈ algebraicClosure (gen t) L := by
  have h1 : x ∈ (AlgebraicIndependent.matroid ℚ L).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact v074912.w323727.w592472 hyi hx
  have hsub : Set.range y ⊆ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩; exact (v816072 t _).mpr (hy i)
  have h2 := ((AlgebraicIndependent.matroid ℚ L).closure_subset_closure hsub).trans
    ((AlgebraicIndependent.matroid ℚ L).closure_closure (Set.range t)).subset h1
  exact (v816072 t x).mp h2

private theorem w708376 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L) (f : Option Unit → L)
    (hf : AlgebraicIndependent ℚ f) (hs : ∀ o, f o ∈ algebraicClosure (gen t) L) : 2 ≤ r := by
  classical
  have w713276 : f none ≠ f (some ()) := fun h => by simpa using hf.injective h
  have hI : (AlgebraicIndependent.matroid ℚ L).Indep (Set.range f) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hf.to_subtype_range
  have hsub : Set.range f ⊆ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) := by
    rintro _ ⟨o, rfl⟩; exact (v816072 t _).mpr (hs o)
  have w286148 : ({f none, f (some ())} : Set L) ⊆ Set.range f := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨none, rfl⟩
    · exact ⟨some (), rfl⟩
  have w612204 : (Set.range t).encard ≤ r := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ r := by
    calc ((2 : ℕ) : ℕ∞) = ({f none, f (some ())} : Set L).encard := (Set.encard_pair w713276).symm
      _ ≤ (Set.range f).encard := Set.encard_le_encard w286148
      _ ≤ (AlgebraicIndependent.matroid ℚ L).eRk ((AlgebraicIndependent.matroid ℚ L).closure (Set.range t)) :=
        hI.encard_le_eRk_of_subset hsub
      _ = (AlgebraicIndependent.matroid ℚ L).eRk (Set.range t) := Matroid.eRk_closure_eq _ _
      _ ≤ (Set.range t).encard := Matroid.eRk_le_encard _ _
      _ ≤ r := w612204
  exact_mod_cast h2

public theorem w682649 : w752532 := by
  intro E L _ _ _ X hX
  refine ⟨w553571 E L X hX, ?_⟩
  intro _ g ι w i₀ r t hw hc ht w327966 w326198
  have hint : ∀ x, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) x →
      x ∈ algebraicClosure (gen t) L := fun x h => by
    rw [mem_algebraicClosure_iff]; exact w364882.w206781 h
  have hc' : algebraMap E.K L (w i₀) ≠ 0 := (map_ne_zero _).mpr hc
  have w966046 : X ≠ 0 := fun h => hX (by rw [h]; exact isAlgebraic_zero)
  have ha := hint _ w327966
  have hy : ∀ i, algebraMap E.K L (E.y i) ∈ algebraicClosure (gen t) L := fun i => by
    have hb := hint _ (w326198 i)
    have he : algebraMap E.K L (E.y i) =
        X * algebraMap E.K L (w i₀) * algebraMap E.K L (E.y i) * (X * algebraMap E.K L (w i₀))⁻¹ := by
      rw [mul_comm (X * algebraMap E.K L (w i₀)) (algebraMap E.K L (E.y i)),
        mul_inv_cancel_right₀ (mul_ne_zero w966046 hc')]
    rw [he]; exact mul_mem hb (inv_mem ha)
  have hind := w553571 E L X hX
  have hyi : AlgebraicIndependent ℚ (fun i => algebraMap E.K L (E.y i)) :=
    (AlgebraicIndependent.option_iff.mp hind).1
  have hw' : ∀ l, algebraMap E.K L (w l) ∈ algebraicClosure (gen t) L := fun l =>
    w364274 t _ hyi hy (w803655 (algebraMap E.K L) (hw l))
  have hXm : X ∈ algebraicClosure (gen t) L := by
    have he : X = X * algebraMap E.K L (w i₀) * (algebraMap E.K L (w i₀))⁻¹ := by
      rw [mul_inv_cancel_right₀ hc']
    rw [he]; exact mul_mem ha (inv_mem (hw' i₀))
  have halg : ∀ x, x ∈ algebraicClosure (gen t) L → IsAlgebraic (gen t) x := fun x h =>
    (mem_algebraicClosure_iff).mp h
  refine ⟨?_, halg _ hXm, fun l => halg _ (mul_mem hXm (hw' l))⟩
  obtain ⟨i⟩ := ‹Nonempty E.τ›
  have hinj : Function.Injective (fun o : Option Unit => o.map fun _ => i) := by
    intro a b h
    rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩
    · rfl
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rfl
  have hcomp := hind.comp _ hinj
  refine w708376 t _ hcomp fun o => ?_
  rcases o with _ | ⟨⟨⟩⟩
  · show X ∈ algebraicClosure (gen t) L
    exact hXm
  · show algebraMap E.K L (E.y i) ∈ algebraicClosure (gen t) L
    exact hy i

end w439130.w611278.w960669.w827218
