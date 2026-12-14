import P.M31453
import P.M63420
import P.M56700

noncomputable section
namespace w439130.v240138
open w881490

theorem w319991 (_h : w489263) : w364395 := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, v600148⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : w931524 Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, w144703, hM, hmax⟩ := v277216 Γ hΓ
  have hE := w753063 hM hmax
  let W : ValuationSubring K :=
    { v202846 M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (v202846 M).zero_mem
        · exact val hE x0 }
  have w511750 : R ≤ W.toSubring := fun a ha => w266337 (w144703 ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => v688623 hM ⟨a.1, a.2⟩
      map_one' := (v688623 hM).map_one
      map_mul' := fun a b => (v688623 hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (v688623 hM).map_zero
      map_add' := fun a b => (v688623 hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, w511750, ψ', fun a => w689626 hM (w144703 ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := w881490.v807956 hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (w122703 c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end w439130.v240138
