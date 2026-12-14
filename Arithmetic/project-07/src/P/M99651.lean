module
public import P.M89716
public import P.M20988
public import P.M56990

@[expose] public section
namespace w387988

open UpperHalfPlane

theorem w339454 (hE : w032589) (hG : w673922) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    w047692 p (w470203 (w012249 p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (w685021 k p
            (((w893473 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (w932128 l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (w685021 k p a τ ^ l)) := by
  have w355565 : 0 < p := (Fact.out : p.Prime).pos
  have w672429 : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact w159769 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := w219988 p l ((Nat.coprime_primes hl Fact.out).mpr w159769)
  have hσ' : σ (w996617 p) = w996617 p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((w893473 l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [w893473, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      w431735 p (w470203 (w012249 p) l) fun τ =>
        w685021 k p a τ ^ l -
          w685021 k p ![(l : ZMod p) * a 0, a 1] (w932128 l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left w672429
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha w672429 hσ' hf hf')
    exact w431735.w206003 p l hl hσ hβ hf (hββ' ▸ hf')
  have H : w047692 p (w470203 (w012249 p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (w685021 k p a τ ^ l -
          w685021 k p ![(l : ZMod p) * a 0, a 1] (w932128 l none τ)) :=
    w047692.v078602 _ fun a ha => w047692.mul w355565
      (fun _ hx _ hy => w854121 hx hy) (w373945 _)
      (w341045 (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end w387988
