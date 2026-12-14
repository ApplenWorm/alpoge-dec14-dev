module
public import P.M30140
public import P.M99651
public import P.M31776

@[expose] public section
namespace w387988

open UpperHalfPlane
open scoped MatrixGroups

private theorem w105003 (hE : w032589) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    w431735 p (w012249 p).toAddSubgroup fun τ => w685021 k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v w573381
  exact ⟨p, β, hβ, h⟩

private theorem w396569 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact w159769 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem w500807 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((w893473 l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [w893473, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := w396569 (p := p) hl w159769
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem w780067 (hE : w032589) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    w047692 p (w012249 p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (w685021 k p
            (((w893473 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (w932128 l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (w373945 _).v121055 (w047692.v078602 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact w047692.mul hp (fun x hx y hy => (w012249 p).mul_mem hx hy)
    (w373945 _) (w341045 ((w105003 hE k p
      (w500807 hl w159769 ha)).w865301 hl.pos))

private theorem w127375 (hE : w032589) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    w047692 p (w012249 p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (w685021 k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((w373945 _).pow hp l).v121055 (w047692.v078602 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact w047692.mul hp (fun x hx y hy => (w012249 p).mul_mem hx hy)
    ((w373945 _).pow hp l)
    (w341045 (w105003 hE k p
      (smul_ne_zero (w396569 hl w159769) ha)))

private theorem w282274 (hW : w341627) (hE : w032589) (hG : w673922)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    w047692 p (w470203 (w012249 p) l) fun τ => w437322 k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ w012249 p, ∀ y ∈ w470203 (w012249 p) l,
      x * y ∈ w470203 (w012249 p) l := fun x hx y hy => w854121 hx hy
  have key := ((w339454 hE hG k p l hl w159769).mul' hp hI
    (w127375 hE k p l hl w159769)).add
    ((w780067 hE k p l hl w159769).mul hp hI
      (w042470 hW hE hG k p l hl w159769))
  convert key using 2 with τ
  simp only [w437322, Fintype.prod_option, w685021]
  ring

theorem w849835 (hW : w341627) (hE : w032589) (hG : w673922) :
    w079657 := by
  intro k p l _ hl w599581
  have w159769 : l ≠ p := by
    rintro rfl
    exact w599581 (dvd_mul_left l 6)
  refine ⟨w655936 hW k p l hl, fun m g => ?_⟩
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero w557112)
  have h := (w282274 hW hE hG k p l hl w159769).rename hinj m
  obtain ⟨A, β, hβ, w354342⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [w655936 hW k p l hl] using w354342

end w387988
