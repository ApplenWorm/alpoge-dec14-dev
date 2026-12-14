import P.M93984
import P.M63400
set_option autoImplicit false

namespace w675311.B
open MvPolynomial
theorem w672924 : w639336 → w280273 → w520513 := fun o go N n d K R _ _ _ _ O π I x w269440 ir w457948 w942729 w511031 d' I' x' V V' md' w710186 w969689 w627172 gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [w627172] using tb.cardinalMk_eq_trdeg
  have f : w803620.w387038 (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, w575353, a, b⟩ := go N n' d K R O π I x w269440 ir w457948 w942729 w511031 V z D g f
  obtain ⟨ρ', w228715, a', b'⟩ := go N n' d' K R O π I' x' w269440 ir md' w710186 w969689 V' z D g' f
  have w628036 : ∀ J y W, w549286 (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ v795985 _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, w803620.w161820 D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (w628036 _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (w628036 _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have w641148 := fun y : R => (o.w641148 K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (w276988.le w228715 g'.1 g'.2.1 w641148 h) (w276988.le w575353 g.1 g.2.1 w641148 fun m q r => (h m q r).symm)
end w675311.B
