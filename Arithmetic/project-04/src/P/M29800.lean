import P.M61470
import P.M08380
import P.M81389
set_option autoImplicit false

namespace w258468.w589727.C
open IntermediateField w803620 w803620.w852492
theorem w177010 (w730013 : w258468.C.w554657) (w676138 : w803620.w846000) (w786356 : w803620.w785269) (w972652 : w803620.w771207) (w938558 : w803620.w920300) (ord : w803620.w453838) (w938749 : w803620.w250492) (w266859 : w803620.w823793) (cn : w803620.w171515) : w258468.C.w310173 := by
  intro k K _ _ _ _ f w281695 n w627172 n0 U fU w395157
  obtain ⟨n', t, ht, e⟩ := w385291 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans w627172)
  obtain ⟨D, hD, -⟩ := (w676138 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (w786356.1 k K f _ t D hD).1
  have hb := v224196 fU w395157 fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have w535036 : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, w271445, a, ha, cp, hs⟩ := (ord k K w281695 _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K w281695 _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos w271445).trans_le ha)
  obtain ⟨F, w824006, w983202, hF⟩ := w938749 k K w281695 _ t D τ _ ty (fU.pow j) a a0 hs
  have w461042 : v021549 k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.w283778.w642101 le_top f))
  obtain ⟨q, t', ht', e'⟩ := w385291 w461042
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact w824006 (bot_unique fun x m => w281695 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (w676138 k F w461042 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (w786356.1 k F w461042 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans w627172).le
  obtain ⟨j', p', N, w279451, l⟩ := low w972652 w938558 w266859 cn f w281695 ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j w535036)
    (w752021 w535036 w395157 w271445) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, w824006, w983202, j, w271445, 2 * 2 ^ n' * a, by positivity, j', p', N, w730013 k K w281695 _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (v952775 n'))))
end w258468.w589727.C
