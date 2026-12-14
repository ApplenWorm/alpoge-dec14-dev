module
public import P.M07362
public import P.M85636

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

abbrev w841372 (r R : ℕ) : Type :=
  Bool × Set (w483981 (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev w124351 (s : w119141) (R : ℕ) : Type :=
  Fin (w406514 s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (w841372 s.β.r R)

variable {s : w119141} {R : ℕ}

def w124351.w021741 (τ : w124351 s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, v370472.w733139 f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def w124351.v022429 (τ : w124351 s R) (A : ℕ) (root : Fin s.β.r) (h : τ.w021741 root) : w695717 s τ.2.1 τ.2.2 where
  lines f := w433795.w467293 f.1.2.1
  ε f := if f.1.1 then 1 else 0
  w421817 f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.w441915
  power_pos := by
    have := s.σ.w234588
    unfold w119141.w441915
    positivity
  w123202 f := f.1.2.1
  root := root
  w050328 f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  w883469 f v w573381 := ⟨v, w573381, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem w433795.w635257.w365650 (hT : w177396) {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
    {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {lam : w962455 s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.w635257 lam B R A U q) {a : Fin (w406514 s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨v413650.v513519 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : w124351 s R) (hτ : τ.w021741 root), Nonempty (C.w993628 (τ.v022429 A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      w919218 (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have w416294 : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.w738851; omega)
    exact w499283 hT _ w416294 (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      w919218 v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.w738851
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have w416294 : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.w738851; omega))
    refine w499283 hT _ w416294 ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.w865349 v i j hij
  choose w187845 w086941 hmf using hfin
  choose m768693 w706241 hmi using hinf
  let w406960 : ∀ l, l ∈ X.S → w841372 s.β.r R := fun l hl => (false, C.w129725 l, w187845 l hl, w086941 l hl)
  let w793657 : InfinitePlace X.F → w841372 s.β.r R := fun v => (true, C.w110820 v, m768693 v, w706241 v)
  let τ : w124351 s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, w406960 l hl = f) ∨ ∃ v, w793657 v = f})
  have hτ : τ.w021741 root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.w662488 hT l root, fun q hq => hq.1⟩
    · exact ⟨C.w312319 hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    w375968 := fun l => if hl : l ∈ X.S then .inr ⟨w406960 l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    w455634 := fun v => ⟨w793657 v, Or.inr ⟨v, rfl⟩⟩
    w738851 := h.w738851
    w176721 := h.w176721
    pow_le := h.pow_le
    w084376 := h.w084376
    w464261 := h.w464261
    w873999 := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    w757149 := fun l hl => ⟨⟨w406960 l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end w439130.w250134
