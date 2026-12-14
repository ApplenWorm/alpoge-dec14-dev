import P.M75986
import P.M03501

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field.w084354
open w541206 w541206.v476208
open w738162 (w060579)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

private theorem w206394 (d : ℕ) (x : k⸨X⸩) : -(d : ℤ) ≤ x.order ↔ ∀ i < -(d : ℤ), x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

private theorem w670796 (a : k) (f : A) : (a • f).1 = a • f.1 := by
  rw [Algebra.smul_def, w075639]; rfl

variable (A) in
def v538031 (d : ℕ) : Submodule k A where
  carrier := {f | -(d : ℤ) ≤ f.1.order}
  add_mem' ha hb := (w206394 _ _).2 fun i hi => by
    simp [(w206394 _ _).1 ha i hi, (w206394 _ _).1 hb i hi]
  zero_mem' := by simp
  smul_mem' a f hf := (w206394 _ _).2 fun i hi => by
    rw [w670796, HahnSeries.coeff_smul, (w206394 _ _).1 hf i hi, smul_zero]

theorem w885111 {d : ℕ} {f : A} : f ∈ v538031 A d ↔ -(d : ℤ) ≤ f.1.order := Iff.rfl

theorem w914300 (c : v174840) (h : w060579 g A) {e : ℕ} (he : 2 * g ≤ e) :
    ∃ f : A, f ≠ 0 ∧ f.1.order = -e := by
  obtain ⟨C, hC, -, rfl⟩ := (c.w930249.w811665 k g A).1 h.1 h.2
  obtain ⟨h1, h2⟩ := (c.w930249.w814691 k g C hC).2.1 e he
  have h0 : (C.f e).coeff (-(e : ℤ)) ≠ 0 := h1 ▸ one_ne_zero
  exact ⟨⟨C.f e, Algebra.subset_adjoin ⟨e, rfl⟩⟩, fun z => h0 (by rw [show C.f e = 0 from Subtype.ext_iff.1 z]; rfl),
    (HahnSeries.order_le_of_coeff_ne_zero h0).antisymm ((w206394 _ _).2 h2)⟩

theorem w505229 (c : v174840) (h : w060579 g A) (d : ℕ) : FiniteDimensional k (v538031 A d) ∧
    finrank k (v538031 A d) ≤ d + 1 ∧ d + 1 ≤ finrank k (v538031 A d) + g ∧
      (2 * g ≤ d → finrank k (v538031 A d) + g = d + 1) := by
  obtain ⟨h1, h2⟩ := id h
  set G := {k : ℕ | ∀ f ∈ A, f.order ≠ -k} with hG
  have hf := Set.finite_of_encard_eq_coe h2
  have hg : G.ncard = g := by simp [Set.ncard, h2]
  have e : {n : ℤ | ∃ v ∈ v538031 A d, v ≠ 0 ∧ (A.val.toAddMonoidHom v).order = n} =
      (fun e : ℕ => -(e : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, w573381, -, rfl⟩
      have := h1 _ v.2
      have w573381 := w885111.1 w573381
      have e : -((-v.1.order).toNat : ℤ) = v.1.order := by omega
      exact ⟨_, ⟨Set.mem_Iic.2 (by omega), fun H => H _ v.2 e.symm⟩, e⟩
    · rintro ⟨n, ⟨hn, H⟩, rfl⟩
      obtain ⟨f, hf, e⟩ : ∃ f ∈ A, f.order = -n := by simpa [hG] using H
      obtain rfl | h0 := eq_or_ne f 0
      · exact ⟨1, by simp [w885111], one_ne_zero, by simpa using e⟩
      · exact ⟨⟨f, hf⟩, w885111.2 (e ▸ by simpa using hn), fun z => h0 (Subtype.ext_iff.1 z), e⟩
  obtain ⟨fin, key⟩ := w843330 A.val.toAddMonoidHom Subtype.val_injective w670796 (v538031 A d)
    (e ▸ ((Set.finite_Iic d).sdiff).image _)
  rw [e, Set.ncard_image_of_injective _ fun a b => by simp] at key
  have s := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iic d) G (Set.finite_Iic d)
  have := Set.ncard_le_ncard (Set.inter_subset_right (s := Set.Iic d)) hf
  rw [Set.ncard_Iic_nat] at s
  refine ⟨fin, by omega, by omega, fun hd => ?_⟩
  rw [Set.inter_eq_right.2 fun i (hi : i ∈ G) => Set.mem_Iic.2 (le_of_not_ge fun hi' =>
    (w914300 c h (hd.trans hi')).elim fun f H => hi _ f.2 H.2)] at s
  omega

end w439130.w705092.Field.w084354
