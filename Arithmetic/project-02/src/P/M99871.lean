import P.M84505
import P.M69557

noncomputable section
namespace w439130.v240138.w692647
open w563048.V IsLocalRing
open scoped Classical

namespace w720594

theorem w424345 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L] {W : ValuationSubring K}
    {f z : L} (w795580 : ∀ c : w590459 W f, c.D.degree = ∑ᶠ V ∈ w037300 W f, (c.E V).degree) (b : v782116 L W)
    (on : b.1 ∈ w037300 W f) (only : ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b'.v807956 f = b.v807956 f → b' = b)
    {D : w385141 K L} (hz : z ∈ w169090 D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, v807956 W f (w404988 W P) = b.v807956 f → D P = 0) : b.2.v121985 (b.1.v040221 z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : w590459 W f :=
    { t := fun O => if O = b.v807956 f then z⁻¹ else 1
      D := (w269440 K z).filter fun P => v807956 W f (w404988 W P) = b.v807956 f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.v121985 (b.1.v040221 z)))
      unit := fun b' w937026 => by
        split_ifs with e
        · rw [only b' w937026 e, map_inv₀, v1, inv_one]
        · exact map_one _
      w630204 := fun P => by
        rw [Finsupp.filter_apply, w042603]
        split_ifs <;> simp [v921748.v121985]
      closed := fun b' w937026 => by
        split_ifs with e
        · rw [only b' w937026 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.w675989 v1]
          simp [v921748.v121985]
        · rw [v005280.w668737, show b'.2.v121985 1 = 0 by simp [v921748.v121985], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have w930378 : ∀ P, c.D P = if v807956 W f (w404988 W P) = b.v807956 f then P.v121985 z else 0 := fun P => by
    rw [← w042603]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.v121985 (b.1.v040221 z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.v121985 (b.1.v040221 z) := by
    rw [w795580 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + w269440 K z - c.D := fun P => by
    have := (w904456 z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, w042603, w930378, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + w269440 K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, w559978, deg] at nn
  omega

end w720594

theorem w716061 (h : w008577) : w692647.v028199 := fun K L _ _ _ _ _ _ W hW f m Q ν w050328 i _ _ hz v1 hD =>
  w720594.w424345 (h.exact K L W hW f m Q ν).2.2.1 _ (ν.w256846 i) (h.w223723 K L W hW f m Q ν w050328 i).2.1 hz v1 hD

end w439130.v240138.w692647
