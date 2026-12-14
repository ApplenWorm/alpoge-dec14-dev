import P.M14448
import P.M98768
import P.M70413
import P.M88125
import P.M70075
import P.M58363
noncomputable section
namespace w439130.w893729.w052580
open Module NumberField KaehlerDifferential w285463
open Scheme (w799124)
open scoped ENNReal NNReal
open w848704 w902588
namespace w142687
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : w032377) (hK : w199692 E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E w687479)
    (_ : Algebra K Ω) (_ : Algebra w687479 Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E w687479 Ω)
    (_ : w030724 w687479 Ω) (X : Frame w687479 Ω), IntermediateField.adjoin w687479 (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, w674330, w399631, _, w514551, w532452, _, w760360, _, w852352, w771264, _, _, w743392, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.w332545 k.w482450 k.tow123865 E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, w674330, w399631, w532452, w514551, w760360, w852352, w771264, w743392, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem w347702 (k : w032377) (hK : w199692 E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), v359387 d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), v359387 d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, v359387 d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.w711236 k.tow123865
  have hR := Scheme.w165256 k.w482450 k.tow123865
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.w667605 k.w482450 hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, w799124 d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional w687479 (X.R w 0) := k.w482450.w581873 w687479 Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank w687479 (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have w573381 : LinearIndependent w687479 fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using w573381.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have w181343 : {φ | w799124 d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = w236986 w687479 Ω := by
      rw [← (hB 1).2.1, h1, w181343, Scheme.w449435.w590988, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end w142687
theorem w142687 : w004149 := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (w142687.w347702 k hK d1).1 m
end w439130.w893729.w052580
