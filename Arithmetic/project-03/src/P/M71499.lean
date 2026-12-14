module
public import P.M52602

@[expose] public section

noncomputable section

namespace w387988.w897473

open w439130.V

namespace w483823

variable {L F : Type} [Field L] [Field F] (z : v294081 L F)

private theorem w557432 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

private theorem v854966 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem v939105 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem v286949 {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [w557432 z ha, w557432 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem, ← map_one z.φ]
  rfl

end w483823

open w483823 in
theorem w473039 : w483823 := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [v767216]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [v511997]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [v286949 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [v854966 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [v939105 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end w387988.w897473
