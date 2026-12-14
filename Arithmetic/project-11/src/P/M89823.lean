import P.M62208

section

noncomputable section
namespace w403962.w179356.v298554.w520924
open w439130 w439130.V _root_.w351061

theorem v728609 {g d : ℕ} (hd : d ≤ g) :
    d + (d + (2 * g + 1) ^ d * (d ^ d + 1) ^ (d * d + 1 + 1)) ≤ 2 ^ (g + 3) ^ 4 := by
  have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h₁ : (2 * g + 1) ^ d ≤ 2 ^ ((g + 1) * g) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left (show 2 * g + 1 ≤ 2 ^ (g + 1) by rw [pow_succ]; omega) d).trans ?_
    exact Nat.pow_le_pow_right (by positivity) hd
  have h₂ : d ^ d + 1 ≤ 2 ^ (g * g + 1) := by
    have h : d ^ d ≤ 2 ^ (g * g) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (show d ≤ 2 ^ g by omega) d).trans
          (Nat.pow_le_pow_right (by positivity) hd)
    have h' : 1 ≤ 2 ^ (g * g) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have h₃ : (d ^ d + 1) ^ (d * d + 1 + 1) ≤ 2 ^ ((g * g + 1) * (g * g + 2)) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right (by positivity) ?_)
    have := Nat.mul_le_mul hd hd
    omega
  have h₄ : (2 * g + 1) ^ d * (d ^ d + 1) ^ (d * d + 1 + 1) ≤
      2 ^ ((g + 1) * g + (g * g + 1) * (g * g + 2)) := by
    exact (Nat.mul_le_mul h₁ h₃).trans_eq (pow_add 2 _ _).symm
  generalize hE : (g + 1) * g + (g * g + 1) * (g * g + 2) = E at h₄
  have h₅ : g + 1 ≤ E := by nlinarith
  have h₆ : E + 1 ≤ (g + 3) ^ 4 := by nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  have h₇ : 2 ^ (g + 1) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos h₅
  have h₈ : 2 ^ (E + 1) ≤ 2 ^ (g + 3) ^ 4 := Nat.pow_le_pow_right two_pos h₆
  rw [pow_succ] at h₇ h₈
  omega

end w403962.w179356.v298554.w520924

namespace w403962.w179356.v298554
open w439130 w439130.V MvPolynomial _root_.w351061 w439130.V.w618655 w520924
open Fintype (card)

theorem w478816 : w520924 := by
  intro w727006 speed g d hd
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → v992012 a P → v992012 b P :=
      fun {a b P} =>
    (w727006 (Fin d) (Fin d) a b P P).1
  let lam : (Fin d → Fin (2 * g + 1)) → Fin d → ℤ := fun f a => ((f a : ℕ) : ℤ) - g
  let x : (Fin d → Fin (2 * g + 1)) → MvPolynomial (Fin d) ℤ := fun f => ∑ a, C (lam f a) * X a
  have hX : ∀ a : Fin d, v992012 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (w727006 (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx : ∀ f, v992012 ((g + 1 + 2) ^ 2) (x f) := by
    intro f
    have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
    have term : ∀ a ∈ (Finset.univ : Finset (Fin d)), v992012 (g + 1) (C (lam f a) * X a) := by
      intro a _
      have hC := (w727006 (Fin d) (Fin d) g 0 0 0).2.2.2.1 (lam f a)
          (by have := (f a).isLt; simp only [lam]; omega)
      exact (w727006 (Fin d) (Fin d) g 1 (C (lam f a)) (X a)).2.2.2.2.2.2.1 hC (hX a)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := w727006 (Fin d) (Fin d) (g + 1) 0 0 0
    have := (hsum Finset.univ (fun a => C (lam f a) * X a) term).1
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact mono (by nlinarith) this
  choose ξ w529691 w117084 using fun f => speed (g + 1) d (x f) (by omega) (hx f)
  have e : g + 1 + 2 = g + 3 := by omega
  rw [e] at w529691 w117084
  refine ⟨Fin d ⊕ ((Fin d → Fin (2 * g + 1)) × (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1))),
    inferInstance, Sum.elim X fun p => ξ p.1 p.2, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
        Fintype.card_fin]
    exact v728609 hd
  · rintro (a | p)
    · have h1 : 1 ≤ w719260 2 ((g + 3) ^ 4) := Nat.one_le_two_pow
      exact mono h1 (hX a)
    · exact w529691 p.1 p.2
  · refine ⟨fun a => ⟨Sum.inl a, rfl⟩, fun l hl => ?_⟩
    let f : Fin d → Fin (2 * g + 1) := fun a => ⟨(l a + g).toNat, by have := hl a; omega⟩
    have hf : lam f = l := funext fun a => by have := hl a; simp only [lam, f]; omega
    have hd' := w117084 f
    simp only [x, hf] at hd'
    intro F _ w θ Λ z β r w050328 hz hΛ hξ hr
    exact hd' F w θ Λ z β r w050328 hz hΛ (fun i => hξ (Sum.inr (f, i))) hr

end w403962.w179356.v298554
