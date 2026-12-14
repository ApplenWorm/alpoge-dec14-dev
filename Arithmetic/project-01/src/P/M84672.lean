import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.B.w074002
open MvPolynomial
variable {σ A R : Type} [CommRing A] [Field R] (ev : MvPolynomial σ A →+* R) {P : Ideal (MvPolynomial σ A)}
theorem w657628 (pr : P.IsPrime) (h0 : ∀ f m, f.IsHomogeneous m → ev f = 0 → f ∈ P) :
    ∃ S : Subring R, ∀ w, w ∈ S ↔ ∃ (f g : MvPolynomial σ A) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ P ∧ w = ev f / ev g := by
  have o : (1 : MvPolynomial σ A) ∉ P := (Ideal.ne_top_iff_one _).1 pr.ne_top
  refine ⟨{ carrier := {w | ∃ (f g : MvPolynomial σ A) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ P ∧ w = ev f / ev g}
            mul_mem' := ?_, add_mem' := ?_, neg_mem' := ?_
            one_mem' := ⟨1, 1, 0, isHomogeneous_one _ _, isHomogeneous_one _ _, o, by simp⟩
            zero_mem' := ⟨0, 1, 0, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, o, by simp⟩ }, fun _ => Iff.rfl⟩
  · rintro _ _ ⟨f, g, m, a, b, c, rfl⟩ ⟨f', g', m', a', b', c', rfl⟩
    exact ⟨f * f', g * g', _, a.mul a', b.mul b', fun h => (pr.mem_or_mem h).elim c c', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  · rintro _ _ ⟨f, g, m, a, b, c, rfl⟩ ⟨f', g', m', a', b', c', rfl⟩
    exact ⟨f * g' + g * f', g * g', _, (a.mul b').add (b.mul a'), b.mul b', fun h => (pr.mem_or_mem h).elim c c', by
      rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (mt (h0 g m b) c) (mt (h0 g' m' b') c')]⟩
  · rintro _ ⟨f, g, m, a, b, c, rfl⟩
    exact ⟨-f, g, m, a.neg, b, c, by rw [map_neg, neg_div]⟩
theorem all {K : Type} [Field K] [Algebra K R] (hK : ∀ c : K, ∃ a b : A, algebraMap K R c = ev (C a) / ev (C b)) (top : IntermediateField.adjoin K {w | ∃ i j, w = ev (X i) / ev (X j)} = ⊤) (w : R) :
    ∃ (f g : MvPolynomial σ A) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ ev g ≠ 0 ∧ w = ev f / ev g := by
  obtain ⟨S, hS⟩ := w657628 ev (RingHom.ker_isPrime ev) fun _ _ _ h => h
  have k : ∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → ev f / ev g ∈ S := fun f g m a b => by
    by_cases z : ev g = 0
    · rw [z, div_zero]
      exact S.zero_mem
    · exact (hS _).2 ⟨f, g, m, a, b, z, rfl⟩
  refine (hS w).1 ?_
  induction top.ge (IntermediateField.mem_top (x := w)) using IntermediateField.adjoin_induction with
  | mem _ h => exact h.elim fun i h => h.elim fun j h => h ▸ k _ _ 1 (isHomogeneous_X _ i) (isHomogeneous_X _ j)
  | algebraMap c => exact (hK c).elim fun a h => h.elim fun b h => h ▸ k _ _ 0 (isHomogeneous_C _ a) (isHomogeneous_C _ b)
  | add _ _ _ _ a b => exact S.add_mem a b
  | mul _ _ _ _ a b => exact S.mul_mem a b
  | inv _ _ h =>
    obtain ⟨f, g, m, a, b, -, rfl⟩ := (hS _).1 h
    exact inv_div (ev f) (ev g) ▸ k g f m b a
theorem w290733 (pr : P.IsPrime) (h0 : ∀ f m, f.IsHomogeneous m → ev f = 0 → f ∈ P) {π : A} {p : R} (hp : ev (C π) = p) (p0 : p ≠ 0) (w462872 : C π ∈ P) {l : σ} (w974855 : X l ∉ P)
    (ord : ∀ f m, f.IsHomogeneous m → ev f ≠ 0 → ∃ (k e : ℕ) (f₀ : MvPolynomial σ A), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ P ∧ ev (X l) ^ e * ev f = p ^ k * ev f₀)
    (al : ∀ w, ∃ (f g : MvPolynomial σ A) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ ev g ≠ 0 ∧ w = ev f / ev g) : ∃ V : ValuationSubring R, IsDiscreteValuationRing V ∧
      (p ≠ 0 ∧ V.valuation p < 1 ∧ ∀ a, V.valuation a < 1 → V.valuation a ≤ V.valuation p) ∧
      (∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → g ∉ P → ev f / ev g ∈ V ∧ (V.valuation (ev f / ev g) < 1 ↔ f ∈ P)) ∧
      ∀ w ∈ V, ∃ (f g : MvPolynomial σ A) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ P ∧ w = ev f / ev g := by
  obtain ⟨S, hS⟩ := w657628 ev pr h0
  have o : (1 : MvPolynomial σ A) ∉ P := (Ideal.ne_top_iff_one _).1 pr.ne_top
  have e1 : ev (C π) / ev 1 = p := by rw [map_one, div_one, hp]
  have pS : p ∈ S := (hS _).2 ⟨_, _, 0, isHomogeneous_C _ π, isHomogeneous_one _ _, o, e1.symm⟩
  have x0 := mt (h0 _ 1 (isHomogeneous_X _ l)) w974855
  have w086941 : ∀ w ≠ 0, ∃ (k : ℕ) (u : R), u ∈ S ∧ u⁻¹ ∈ S ∧ (w = p ^ k * u ∨ w⁻¹ = p ^ (k + 1) * u) := fun w w579066 => by
    obtain ⟨f, g, m, a, b, w586492, rfl⟩ := al w
    have w085608 := (div_ne_zero_iff.1 w579066).1
    obtain ⟨k, e, F, a1, a2, a3⟩ := ord f m a w085608
    obtain ⟨k', e', G, w747348, w583709, w462446⟩ := ord g m b w586492
    have n : ∀ {s H}, H ∉ P → X l ^ s * H ∉ P := fun c h => (pr.mem_or_mem h).elim (fun h => w974855 (pr.mem_of_pow_mem _ h)) c
    have c1 := (isHomogeneous_X_pow l e').mul a1
    have c2 : (X l ^ e * G).IsHomogeneous (e' + (e + m)) := add_left_comm e e' m ▸ (isHomogeneous_X_pow l e).mul w747348
    have u1 := (hS _).2 ⟨_, _, _, c1, c2, n w583709, rfl⟩
    have w780697 := (hS _).2 ⟨_, _, _, c2, c1, n a2, rfl⟩
    have w042989 := mt (h0 F _ a1) a2
    have w400965 := mt (h0 G _ w747348) w583709
    rw [← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ x0)] at a3 w462446
    rcases le_or_gt k' k with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨t, _, u1, by rwa [inv_div], .inl ?_⟩
      rw [a3, w462446, map_mul, map_mul, map_pow, map_pow]
      field_simp
      ring
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      refine ⟨t, _, w780697, by rwa [inv_div], .inr ?_⟩
      rw [a3, w462446, map_mul, map_mul, map_pow, map_pow]
      field_simp
      ring
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring R, ∀ w, w ∈ V ↔ w ∈ S := ⟨⟨S, fun w => by
    by_cases z : w = 0
    · exact .inl (z ▸ S.zero_mem)
    · obtain ⟨k, u, a, -, h | h⟩ := w086941 w z
      · exact .inl (by rw [h]; exact S.mul_mem (S.pow_mem pS _) a)
      · exact .inr (by rw [h]; exact S.mul_mem (S.pow_mem pS _) a)⟩, fun _ => Iff.rfl⟩
  simp only [← hV] at hS pS w086941
  have lt : ∀ w, V.valuation w < 1 ↔ w = 0 ∨ w⁻¹ ∉ V := fun w => V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
  have w161593 : ∀ f g m, f.IsHomogeneous m → g.IsHomogeneous m → g ∉ P → ev f / ev g ∈ V ∧ (V.valuation (ev f / ev g) < 1 ↔ f ∈ P) := fun f g m a b c => by
    refine ⟨(hS _).2 ⟨f, g, m, a, b, c, rfl⟩, (lt _).trans ⟨fun h => by_contra fun n => h.elim (div_ne_zero (mt (h0 f m a) n) (mt (h0 g m b) c))
      fun h => h ((hS _).2 ⟨g, f, m, b, a, n, inv_div _ _⟩), fun h => or_iff_not_imp_left.2 fun z i => ?_⟩⟩
    obtain ⟨f', g', m', a', b', c', e⟩ := (hS _).1 i
    rw [inv_div, div_eq_div_iff (div_ne_zero_iff.1 z).1 (mt (h0 g' m' b') c'), mul_comm (ev f')] at e
    have := P.add_mem (h0 _ _ ((b.mul b').sub (a.mul a')) (by rw [map_sub, map_mul, map_mul, e, sub_self])) (P.mul_mem_right f' h)
    rw [sub_add_cancel] at this
    exact (pr.mem_or_mem this).elim c c'
  have p1 : V.valuation p < 1 := e1 ▸ (w161593 _ _ 0 (isHomogeneous_C _ π) (isHomogeneous_one _ _) o).2.2 w462872
  have fac : ∀ w ∈ V, w ≠ 0 → ∃ (k : ℕ) (u : R), u ∈ V ∧ u⁻¹ ∈ V ∧ w = p ^ k * u := fun w m z => (w086941 w z).imp fun k h => h.imp fun u h => ⟨h.1, h.2.1, h.2.2.resolve_right fun e =>
    ((lt p).1 p1).resolve_left p0 (by
      rw [show p⁻¹ = w * (p ^ k * u) from inv_eq_of_mul_eq_one_right (by rw [mul_left_comm, ← mul_assoc p, ← pow_succ', ← e, mul_inv_cancel₀ z])]
      exact mul_mem m (mul_mem (pow_mem pS k) h.1))⟩
  have un : ∀ a, V.valuation a < 1 → V.valuation a ≤ V.valuation p := fun a h => by
    by_cases z : a = 0
    · rw [z, map_zero]
      exact zero_le
    obtain ⟨_ | k, u, b, c, rfl⟩ := fac a ((V.valuation_le_one_iff a).1 h.le) z
    · rw [pow_zero, one_mul] at h z
      exact (((lt u).1 h).elim z (· c)).elim
    · exact (V.valuation_le_iff _ _).2 ⟨⟨p ^ k * u, mul_mem (pow_mem pS k) b⟩, by ring⟩
  refine ⟨V, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨⟨p, pS⟩, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (fun z => p0 (congrArg Subtype.val z))
    (le_antisymm (fun (a : V) h => by
      obtain ⟨c, e⟩ := (V.valuation_le_iff _ _).1 (un a ((V.valuation_lt_one_iff a).1 h))
      exact Ideal.mem_span_singleton'.2 ⟨c, Subtype.ext e⟩)
      ((Ideal.span_singleton_le_iff_mem _).2 ((V.valuation_lt_one_iff _).2 p1))), fun {a} z => ?_⟩, ⟨p0, p1, un⟩, w161593, fun w => (hS w).1⟩
  have a0 : a.1 ≠ 0 := fun e => z (Subtype.ext e)
  obtain ⟨k, u, b, c, e⟩ := fac a a.2 a0
  have u0 : u ≠ 0 := right_ne_zero_of_mul (e ▸ a0)
  exact ⟨k, ⟨⟨u, b⟩, ⟨u⁻¹, c⟩, Subtype.ext (mul_inv_cancel₀ u0), Subtype.ext (inv_mul_cancel₀ u0)⟩, Subtype.ext e.symm⟩
end w675311.B.w074002
