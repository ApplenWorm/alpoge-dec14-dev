module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

theorem w915807 : w095139 := by
  intro w107372 w572827 k A _ _ _ F α s b ν Q r e e' hr hQ hν w432456
  obtain ⟨hmono, -, hmul⟩ := w107372 k A F
  have hC := (w572827 k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ w331577 F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν w432456
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => w432456 j (Finset.mem_insert_of_mem hj))
      have w149773 := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) w149773)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV w149773) hQ)
      · have w745081 : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [w432456 i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul w745081 hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν w432456
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end w439130.w250134.v370472
