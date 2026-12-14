import P.M19154
set_option autoImplicit false

namespace w675311.B.w276988
open w803620
variable {K R : Type} [Field K] [Field R] [Algebra K R]
theorem val {V : ValuationSubring R} (d : IsDiscreteValuationRing V) {π : K} (u : w369767 V (algebraMap K R π)) {a : R} (n : a ≠ 0) : ∃ c : K, V.valuation (algebraMap K R c) = V.valuation a := by
  have i : Irreducible (⟨_, (V.valuation_le_one_iff _).1 u.2.1.le⟩ : V) := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (fun e => u.1 (congrArg Subtype.val e))
    (le_antisymm (fun x m => Ideal.mem_span_singleton'.2 (((V.valuation_le_iff _ _).1 (u.2.2 _ ((V.valuation_lt_one_iff x).1 m))).imp fun _ e => Subtype.ext e))
      ((Ideal.span_singleton_le_iff_mem _).2 ((V.valuation_lt_one_iff _).2 u.2.1)))
  have k : ∀ a ≠ 0, a ∈ V → ∃ c : K, V.valuation (algebraMap K R c) = V.valuation a := fun a n m => by
    obtain ⟨j, e, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨a, m⟩) (fun e => n (congrArg Subtype.val e)) i
    exact ⟨π ^ j, by rw [show a = e.1.1 * algebraMap K R π ^ j from congrArg Subtype.val h, map_mul, V.valuation_unit, one_mul, map_pow]⟩
  refine (V.mem_or_inv_mem a).elim (k a n) fun m => ?_
  obtain ⟨c, e⟩ := k _ (inv_ne_zero n) m
  exact ⟨c⁻¹, by rw [map_inv₀, map_inv₀, e, map_inv₀, inv_inv]⟩
theorem le {n : ℕ} {D : Fin n → Derivation K R R} {V V' : ValuationSubring R} {ρ ρ' : R} (n' : ρ' ≠ 0) (d : IsDiscreteValuationRing V') {π : K} (u : w369767 V' (algebraMap K R π))
    (w641148 : ∀ f : R, ∃ m > 0, ∃ g ≠ 0, w161820 D m (fun O => (ht ![f] O)⁻¹) g)
    (h : ∀ m g, w161820 D m (fun _ => 1) g → (V.valuation g ≤ V.valuation ρ ^ m ↔ V'.valuation g ≤ V'.valuation ρ' ^ m)) : V ≤ V' := fun f hf => by
  obtain ⟨m, -, g, w586492, b⟩ := w641148 f
  obtain ⟨c, e⟩ := val d u (div_ne_zero (pow_ne_zero m n') w586492)
  rw [map_div₀, eq_div_iff (V'.valuation.ne_zero_iff.2 w586492), ← map_mul, map_pow] at e
  have r : ∀ a, (∀ O : ValuationSubring R, O.valuation a ≤ ht ![f] O) → w161820 D m (fun _ => 1) (a * (algebraMap K R c * g)) := fun a l O o =>
    ((b O o).smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o.2 c)))).smul (mul_inv_le_one_of_le₀ (l O) zero_le)
  have r1 := r 1 fun O => (map_one O.valuation).trans_le (w017923 _ _)
  rw [one_mul] at r1
  have := (h m _ (r f fun O => w647261 ![f] O 0)).1 ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' ((V.valuation_le_one_iff f).2 hf)).trans ((h m _ r1).2 e.le)))
  rw [map_mul, e] at this
  exact (V'.valuation_le_one_iff f).1 ((mul_le_iff_le_one_left (pow_pos (V'.valuation.pos_iff.2 n') m)).1 this)
end w675311.B.w276988
