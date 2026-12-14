import P.M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w630197)

namespace w296552

theorem w295085 {p : ℕ} {L : Type} [w694147 L] {e f : ℕ → w033884 L} {x : ℕ → w560912 L} {y z : w560912 L}
    (h : w775657 p (fun D => e D • x D) y) (h' : w775657 p (fun D => f D • y) z) :
    w775657 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem w466277 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : w702044 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : w702044 p) * WittVector.teichmuller p (-1 : w702044 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : v608917 p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : w702044 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (w702044 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem w019850 (D : ℕ) : w717125 D (-1 : (w702044 p)ˣ) = -1 :=
  Units.ext (by simp [w717125])

variable {W : w630197 p} {n : ℕ}

theorem w388491 (L : ZMod (p ^ n) → w816164 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (w702044 p)ˣ) :
    w287216 (w506758 L D w (w945090 D (u : w702044 p))) =
      w287216 ((L 0).tor p D (w717125 D u⁻¹)) * w287216 ((L (w * 2⁻¹)).tor p D (w717125 D (-1))) *
        w287216 ((L 0).tor p D (w717125 D (-1))) * w287216 ((L 0).tor p D (w717125 D u)) := by
  have h : w945090 D (u : w702044 p) ≠ 0 := (w717125 D u).ne_zero
  have hu : Units.mk0 (w945090 D (u : w702044 p)) h = w717125 D u := Units.ext rfl
  have hi : w717125 D u⁻¹ = (w717125 D u)⁻¹ := map_inv (Units.map _) u
  unfold w506758
  simp only [h, ↓reduceDIte]
  rw [hu, w585824, hi, w019850]
  simp only [map_mul, map_inv, mul_assoc]

end w296552

open w296552 in
theorem w116395 : w296552 := by
  intro p _ _ W n ζ ξ V L hp w693142 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : w945090 D (0 : w702044 p) = 0 := map_zero _
    beta_reduce
    simp only [root, w229724, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact w623087.v419109 _ le_rfl
  · set u := Units.mk0 t ht
    have step := w295085 (w295085 (w295085 (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : w702044 p) from rfl, w388491, mul_smul, mul_smul, mul_smul]
    · have hframe : w012146 (w306335 (y + WittVector.teichmuller p t * (w.val : v608917 p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [w306335] at h1
      refine w693142.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [w306335]
      · simp only [w306335, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, w466277 hp]
        rw [show (u : w702044 p) = t from rfl]
        have w414016 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : v608917 p) ^ n ∣ (w.val : v608917 p) - 2 * ((w * 2⁻¹).val : v608917 p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (v608917 p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * w414016

end w439130.w906888.w565755
