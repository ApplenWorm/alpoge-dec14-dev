module
public import P.M56052
public import P.M00009
public import P.M16255
import all P.M16255

@[expose] public section

noncomputable section

open w357961 NumberField Module w351061 w439130.V.w618655
open w439130.v896959 (w627752)

namespace w439130.w250134

section w738162
variable {A φ : Type} [CommRing A]

def w105708 (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : w281707 p A, ∃ Φ : w499213 p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ w714333 p (Z f) (k * p), Φ = v545052 p (β f) ^ p * r

theorem w105708.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : w105708 k Z β) (hk : k ≤ k') :
    w105708 k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, w120671, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, w120671, fun f => ?_⟩
  obtain ⟨r, hr, w905033⟩ := hΦ f
  exact ⟨r, w251555 le_rfl (Nat.mul_le_mul_right p hk) hr, w905033⟩

private def w852414 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (w080701.w702044 p)) (hx : w604488 I x) : w281707 p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem w171009 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (w080701.w702044 p)) (hx : w604488 I x) (l : ι) :
    w852414 x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [w852414]

theorem w105708.w846054 {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : w105708 k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (w512847 : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    w129244 I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, w120671, hΦ⟩ := h p hp (w852414 x₀ hx₀)
  choose r hr w905033 using hΦ
  have hrep : ∀ f, w613341 p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := w014560 (w512847 f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR w599816 using hrep
  have key : ∀ x (hx : w604488 I x) f, w011551 p z β R x f = Φ (w852414 x hx) := by
    intro x hx f
    rw [w905033 f]
    simp only [w011551, Pi.mul_apply, Pi.pow_apply, w395258, w599816 f, w171009]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact w120671

end w738162

end w439130.w250134
