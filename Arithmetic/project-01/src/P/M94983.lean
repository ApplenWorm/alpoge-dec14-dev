import P.M32477
import P.M19154
set_option autoImplicit false

namespace w675311.D
open w803620 in
theorem w561525.le {K R : Type} [Field K] [Field R] [Algebra K R] {n : ℕ} {D : Fin n → Derivation K R R} {V V' : ValuationSubring R} {ρ ρ' : R} (n' : ρ' ≠ 0)
    (d : ∀ w, ∃ c, V'.valuation w = V'.valuation (algebraMap K R c)) (w641148 : ∀ f : R, ∃ m > 0, ∃ g ≠ 0, w161820 D m (fun O => (ht ![f] O)⁻¹) g)
    (h : ∀ m g, w161820 D m (fun _ => 1) g → (V.valuation g ≤ V.valuation ρ ^ m ↔ V'.valuation g ≤ V'.valuation ρ' ^ m)) : V ≤ V' := fun f hf => by
  obtain ⟨m, -, g, w586492, b⟩ := w641148 f
  obtain ⟨c, e⟩ := d (ρ' ^ m / g)
  replace e := e.symm
  rw [map_div₀, eq_div_iff (V'.valuation.ne_zero_iff.2 w586492), ← map_mul, map_pow] at e
  have r : ∀ a, (∀ O : ValuationSubring R, O.valuation a ≤ ht ![f] O) → w161820 D m (fun _ => 1) (a * (algebraMap K R c * g)) := fun a l O o =>
    ((b O o).smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o.2 c)))).smul (mul_inv_le_one_of_le₀ (l O) zero_le)
  have r1 := r 1 fun O => (map_one O.valuation).trans_le (w017923 _ _)
  rw [one_mul] at r1
  have := (h m _ (r f fun O => w647261 ![f] O 0)).1 ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' ((V.valuation_le_one_iff f).2 hf)).trans ((h m _ r1).2 e.le)))
  rw [map_mul, e] at this
  exact (V'.valuation_le_one_iff f).1 ((mul_le_iff_le_one_left (pow_pos (V'.valuation.pos_iff.2 n') m)).1 this)

theorem w408267 : w211197 → w582018 := fun o n K R _ _ _ _ O V z D f gt k => by
  obtain ⟨ρ, w575353, a, b⟩ := (k true).2.1
  obtain ⟨ρ', w228715, a', b'⟩ := (k false).2.1
  have w628036 : ∀ i, ∀ c ∈ O, algebraMap K R c ∈ V i := fun i c m => (k i).1.ge m
  have h : ∀ m q, w803620.w161820 D m (fun _ => 1) q → ((V true).valuation q ≤ (V true).valuation ρ ^ m ↔ (V false).valuation q ≤ (V false).valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l _ (w628036 false)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l _ (w628036 true)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have w641148 := fun y : R => (o.w641148 K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (w561525.le w228715 (k false).2.2 w641148 h) (w561525.le w575353 (k true).2.2 w641148 fun m q r => (h m q r).symm)
end w675311.D
