module
public import P.M81117
public import P.M11592

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414

def v724479 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (w364015 r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem w948202 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (v724479 r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem w927926 {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : v724479 r t b l ε = v724479 r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [w948202, Prod.mk.injEq] at h'
  exact h'

variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t}

namespace v601116
variable (D : E.v601116)

@[simp] theorem w579359 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.v812463 b x u (v724479 r t b'' l ε) = x l * aeval x (D.H b b'' ε) * w989286 u ε := by
  simp [v812463]

theorem w260176 (hT : ∀ j, T.w449565 j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.w360555 (hT b₀) h1 h0
  have hQ' : T.w588642 Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.w400288 hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.w400288 hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.w807773 b₀ L _) hQ, T.ext (D.w807773 b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.w056556 b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.w034093 b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (w983244 _ ε).ne_zero

theorem w343667 (hT : ∀ j, T.w449565 j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.v812463 b₀ ξ u (v724479 r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [w579359]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.w360555 (hT b₀) h1 h0
    rw [D.w622270 b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.w260176 hT h1 h0 hb ε)) (w983244 _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (w364015 r t + 1)) k}

theorem w117881 (w694965 : v178736 ρ') (hC : D.v468098 ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (w364015 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (v724479 r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (v724479 r t b₀ b₀ none))⁻¹ • x = D.v812463 b₀ ξ u := by
  refine hC L b₀ _ (show (x (v724479 r t b₀ b₀ none))⁻¹ * x (v724479 r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := w694965 i
  rw [w277221.w465852 hd, hx i, mul_zero]

end v601116
end w436414
end w387988.w430892
