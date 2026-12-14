import P.M33989
import P.M09188

set_option autoImplicit false
namespace w258468.w332925.W
open Set
open w258468.W (w488775 E w806956 w197049)
theorem w481666 (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : w488775 7 3 s (s ^ 4 + 1) := .v639272 (.pow .v570375 .v952775)
  have n : w488775 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.v570375 le_rfl) (.mul (.v570375 le_rfl) (.mul (.v570375 le_rfl) (.mul t t)))
  exact w488775.mono (j := 9) (.add (.pow .v952775 n) (.mul n (w488775.add t t).mono))
theorem w368114 (w269440 : w803620.w866873) (w939172 : w258468.W.w358022) (w191708 : w258468.W.w342439) : w258468.W.w032088 := by
  refine ⟨_, w481666, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D w357546 ι _ ξ top cs x1 rel w321856
  obtain ⟨μ, _, w, w125023, r1, r2, w080042⟩ := v452872 (n := s ^ 4) ξ
  replace w125023 := w125023.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, w773159, ch⟩ := v347419 w
  have d := w939172 k K
  have d1 : ∀ a, w806956 k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, w806956 k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, w806956 k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases w080042 i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have w485701 := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos w125023), x, r1.trans w773159, ((d ι _ ξ x _ _).2.1 w485701).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ w125023))),
    fun m g h => w191708 k K fg σ z D w357546 ι ξ top s m g x1 rel w321856 fun O u y i w553883 c => ?_⟩
  obtain ⟨b, w277002, w635820, hb⟩ := ch O
  have w736026 := (w269440 k K fg σ O u i w553883).2.1
  rcases c with ⟨c1, c2, w915672⟩ | c
  · choose J w513829 using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (w915672.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext w513829
    exact h O b J ⟨⟨w277002, w635820, u, i, w553883, fun j n => hb _ (r1 (c1 j n)) (w736026 j)⟩, .inl w915672⟩
  · have w585824 : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J w513829 using fun a => hb (u a) (w585824 a) (w736026 a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext w513829
    exact h O b J ⟨⟨w277002, w635820, _, i, w553883, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => w773159 (w585824 j), i, w553883⟩⟩
end w258468.w332925.W
