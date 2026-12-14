module
public import P.M06901

public section

namespace w439130.w611278.w141474

open w439130.v587466 v160468

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] {y : ι → K}

private theorem w347125 (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    (((w475831 B hy o a * (w475831 B hy o c)⁻¹ : (w208618 B y)ˣ) : w208618 B y) : K) =
      y a / y c :=
  div_mul_div_cancel₀ (hy o)

private theorem w872880 (hy : ∀ a, y a ≠ 0) (o c : ι) :
    (w709580 B (w475831 B hy o) c).map (w208618 B y).val = w667821 B y c := by
  rw [w709580, AlgHom.map_adjoin, ← Set.range_comp, w667821]
  congr 1
  exact congrArg Set.range (funext fun a => w347125 hy o a c)

theorem w952308 : w963287 := by
  intro B K ι _ _ _ y hy o
  have hinj : Function.Injective (w208618 B y).val := Subtype.val_injective
  refine ⟨fun c v => ?_, ?_, fun c hc => ?_⟩
  · rw [← w872880 hy o c, Subalgebra.mem_map]
    exact ⟨fun w573381 => ⟨v, w573381, rfl⟩, fun ⟨w, hw, hwv⟩ => hinj hwv ▸ hw⟩
  · refine Subalgebra.map_injective hinj ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine le_antisymm (Algebra.adjoin_le fun _ ⟨v, _, w573381⟩ => w573381 ▸ v.2) (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨a, c⟩, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← w347125 (B := B) hy o a c]
    exact mul_mem (Algebra.subset_adjoin ⟨_, .inl ⟨a, rfl⟩, rfl⟩)
      (Algebra.subset_adjoin ⟨_, .inr ⟨c, rfl⟩, rfl⟩)
  · exact Algebra.FormallySmooth.of_equiv
      ((Subalgebra.equivMapOfInjective _ _ hinj).trans
        (Subalgebra.equivOfEq _ _ (w872880 hy o c))).symm

end w439130.w611278.w141474
