import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

namespace w417621
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le {O : ValuationSubring L} {d : Derivation K L L} {κ a a' : L} (w450000 : κ ≠ 0)
    (h : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (ha : O.valuation (d a) = O.valuation κ)
    (h' : O.valuation a' < 1) : O.valuation a' ≤ O.valuation a := by
  by_contra n
  rw [not_le] at n
  have p : 0 < O.valuation a' := zero_le.trans_lt n
  have a0 : a' ≠ 0 := fun e => by simp [e] at p
  have w794211 : 0 < O.valuation κ := (Valuation.pos_iff _).2 w450000
  have hw : O.valuation (a / a') < 1 := by rwa [map_div₀, div_lt_one₀ p]
  have small : ∀ x y : L, O.valuation x < 1 → O.valuation y < 1 → O.valuation (x • d y) < O.valuation κ := by
    intro x y hx hy
    rw [smul_eq_mul, map_mul]
    exact (mul_le_mul_right (h y ((O.valuation_le_one_iff y).1 hy.le)) _).trans_lt (mul_lt_of_lt_one_left w794211 hx)
  have e : d a = a' • d (a / a') + (a / a') • d a' := by rw [← d.leibniz, mul_div_cancel₀ _ a0]
  exact (e ▸ ha).not_lt (Valuation.map_add_lt _ (small _ _ h' hw) (small _ _ hw h'))

theorem w118672 {O : ValuationSubring L} {d : Derivation K L L} {κ κ' a a' : L} (w450000 : κ / a ≠ 0) (m : a ∈ O) (m' : a' ∈ O)
    (h₁ : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (h₂ : ∃ f ∈ O, O.valuation (d f) = O.valuation κ)
    (h₃ : O.valuation a < 1 → O.valuation (d a) = O.valuation κ)
    (h₁' : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ') (h₂' : ∃ f ∈ O, O.valuation (d f) = O.valuation κ')
    (h₃' : O.valuation a' < 1 → O.valuation (d a') = O.valuation κ') (i : O.valuation a < 1 ↔ O.valuation a' < 1) :
    O.valuation (κ / a) = O.valuation (κ' / a') := by
  obtain ⟨f, hf, e⟩ := h₂
  obtain ⟨f', hf', e'⟩ := h₂'
  have w568829 : O.valuation κ = O.valuation κ' := le_antisymm (e ▸ h₁' f hf) (e' ▸ h₁ f' hf')
  have w456038 := (div_ne_zero_iff.1 w450000).1
  rw [map_div₀, map_div₀, w568829]
  congr 1
  by_cases c : O.valuation a < 1
  · exact le_antisymm (le w456038 h₁ ((h₃' (i.1 c)).trans w568829.symm) c) (le w456038 h₁ (h₃ c) (i.1 c))
  · rw [((O.valuation_le_one_iff a).2 m).antisymm (not_lt.1 c),
      ((O.valuation_le_one_iff a').2 m').antisymm (not_lt.1 (mt i.2 c))]

theorem w459871 [CharZero K] (C : w285463 K) : ∃ d : Derivation K C.field C.field, d ≠ 0 := by
  obtain ⟨-, ⟨t, ht⟩, h⟩ := w519636.w572472 K C.field (w519636.w878208 K C).1
  have n : D K C.field t ≠ 0 := fun e => one_ne_zero (α := C.field) ((h t ht).1 (by simp [e]))
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff C.field, not_forall] at n
  obtain ⟨l, hl⟩ := n
  exact ⟨LinearMap.compDer l (D K C.field), fun e => hl (Derivation.congr_fun e t)⟩

theorem v164908 {E : Type} [Field E] {σ : E →+* K} {n : ℕ} {a : Fin n → E} (h : σ ∘ a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun _ => map_zero σ)

end w417621
open w417621

theorem w138714 (h : w424773) : v879065 := by
  intro Φ Φ' g m _
  obtain ⟨N, hN⟩ := h.w206998 Φ Φ'
  obtain ⟨c, hc⟩ := h.w893869 Φ.k Φ'.k N Φ.pos Φ'.pos
  refine ⟨c, fun F _ _ P w w' _ hw hw' => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨⟨C, p, hp⟩, -⟩ := w519636.w842758 F K P.C
  obtain ⟨x, hx⟩ : ∃ x : C.v294081, p x.v903378 = P.x.v903378 := ⟨_, w177317.w683099 hp P.x⟩
  obtain ⟨t, i, hi, w512847, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.w690660 Φ m F K P w C p x hw hp hx
  obtain ⟨t', i', hi', hZ', E', _, _, σ', a', b', ha', hb', rfl⟩ := h.w690660 Φ' m F K P w' C p x hw' hp hx
  obtain ⟨d, hd⟩ := w459871 C
  have off : x.v903378 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  obtain ⟨S, hq, hS⟩ := h.w915741 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (w512847 ▸ e))
  obtain ⟨S', hq', hS'⟩ := h.w915741 Φ' K ⟨C, t', i', hi'⟩ x d hd (fun e => off (hZ' ▸ e))
  have both : ∀ O : ValuationSubring C.field, Over K O → S.Le S' O ∧ S'.Le S O := fun O hO => by
    obtain ⟨-, e, he⟩ := w519636.w878208 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨O, hO⟩
    have hz' : O.toSubring = w461946 z := by rw [← (he z).1, hz]
    obtain ⟨κ, α, m₁, s, h₁, h₂, h₃, h₄⟩ := hS z O hz'
    obtain ⟨κ', α', m₁', s', h₁', h₂', h₃', w565975⟩ := hS' z O hz'
    have e := w118672 s.1 m₁ m₁' h₁ h₂ h₃ h₁' h₂' h₃' (h₄.trans ((Set.ext_iff.1 (w512847.trans hZ'.symm) z).trans w565975.symm))
    exact ⟨((h.w500210 _ O _ _ _ _ _ _ Φ.pos S.w253090 s).2 _ _ _ _ _ _ Φ'.pos S'.w253090 s').2 e.le,
      ((h.w500210 _ O _ _ _ _ _ _ Φ'.pos S'.w253090 s').2 _ _ _ _ _ _ Φ.pos S.w253090 s).2 e.ge⟩
  have all := hN K C.field d S S' (hq ▸ (w967141 w519636 _ K ⟨C, t, i, hi⟩).1.2.1)
    (hq' ▸ (w967141 w519636 _ K ⟨C, t', i', hi'⟩).1.2.1) fun O hO => (both O hO).1
  obtain ⟨e, he⟩ := w519636.w957780 K C
  obtain ⟨r₁, r₂⟩ := h.w600129 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (he x) ha hb
  obtain ⟨r₃, r₄⟩ := h.w600129 Φ' K ⟨C, t', i', hi'⟩ x d S' _ _ _ hq' (he x) ha' hb'
  obtain ⟨l, w702372, hl⟩ := h.w835674 K C.field _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ (e x).2 r₁ r₂ r₃ r₄ (both _ (e x).2.1).1
    (both _ (e x).2.1).2 all
  exact hc K E E' σ σ' _ _ _ _ a b a' b' l (v164908 ha.1) (v164908 hb.1) (v164908 ha'.1) (v164908 hb'.1) w702372 hl

end w439130.v240138.w478512
