module
public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 MvPolynomial NumberField

theorem w040018 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CharZero (WittVector p K) := by
  have hp : (p : WittVector p K) ≠ 0 := by
    intro h
    have h1 := WittVector.coeff_p_pow (p := p) (R := K) 1
    rw [pow_one, h, WittVector.zero_coeff] at h1
    exact zero_ne_one h1
  refine charZero_of_inj_zero fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_contra h0
    by_cases hd : p ∣ n
    · obtain ⟨n', rfl⟩ := hd
      have hn' : n' ≠ 0 := by rintro rfl; exact h0 (mul_zero p)
      have hlt : n' < p * n' :=
        lt_mul_left (Nat.pos_of_ne_zero hn') (Fact.out : p.Prime).one_lt
      push_cast at hn
      exact mul_ne_zero hp (fun h => hn' (ih n' hlt h)) hn
    · have := congrArg (WittVector.constantCoeff (p := p) (R := K)) hn
      rw [map_natCast, map_zero, CharP.cast_eq_zero_iff K p] at this
      exact hd this

theorem w557091 {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ℕ}
    (P Q : MvPolynomial (Fin d) R)
    (h : ∀ m : Fin d → ℤ, eval (fun i => (m i : R)) P = eval (fun i => (m i : R)) Q) : P = Q := by
  classical
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_at_prod_finset (P - Q)
    (fun _ => (Finset.range ((P - Q).totalDegree + 1)).image fun k : ℕ => ((k : ℤ) : R))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    · exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ i)
    · intro a b hab
      exact_mod_cast (Int.cast_injective hab : (a : ℤ) = b)
  · choose k _ hkx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (((k i : ℕ) : ℤ) : R) := funext fun i => (hkx i).symm
    rw [hx', map_sub, h, sub_self]

theorem w944433 : w918721 := by
  intro F _ _ d θ f Δ co Nf p _ σ _ hN hσ
  have : CharZero (WittVector p (w080701.w702044 p)) := w040018 p _
  refine w557091 _ _ fun m => ?_
  have hx : ∀ i, (∑ a : Fin d, σ i (θ ^ (a : ℕ)) * ((m a : ℤ) : WittVector p (w080701.w702044 p))) =
      σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]
  calc eval (fun i => ((m i : ℤ) : WittVector p (w080701.w702044 p)))
        (∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a)
      = ∏ i : Fin d, σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
        simp only [map_prod, map_sum, map_mul, eval_C, eval_X]
        exact Finset.prod_congr rfl fun i _ => (hx i).trans (map_sum _ _ _)
    _ = ((Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) : ℤ) : WittVector p (w080701.w702044 p)) := hσ _
    _ = ((eval m Nf : ℤ) : WittVector p (w080701.w702044 p)) := by rw [hN]
    _ = eval (fun i => ((m i : ℤ) : WittVector p (w080701.w702044 p))) (map (Int.castRingHom _) Nf) := by
        clear hN
        induction Nf using MvPolynomial.induction_on with
        | C a => simp
        | add P Q hP hQ => simp [hP, hQ]
        | mul_X P i hP => simp [hP]

end w439130
