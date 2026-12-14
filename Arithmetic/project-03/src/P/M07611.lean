import P.M35885
import P.M65371

namespace w439130.w285463
open w705092 w250134 w563048.V Module NumberField IsDedekindDomain IntermediateField Filter

def v176223 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.w236986 → C.w392824 S →
    w779398 F C.field (8 * C.w236986 - 8) (A (C.w236986 + finrank ℚ F) * w969218 F S)

theorem w123913 {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : w782387 k L g) : w523590 k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem w985665 (w739279 : w508443) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : w782387 k L g) : w563048.V.w236986 k L = g := by
  have := w123913 h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := L)
  obtain ⟨m, hm, w641148⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (w269440 k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [w674317 tr]
  have key (P : v921748 k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (w269440 k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (w269440 k φ)⁻ P = max (-P.v121985 φ) 0 := by simp [negPart_def, w042603]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.v121985 φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.w866371 φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.w719894 ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.w719894 ne,
        WithZero.exp_nsmul]
  have eq : w146028 k φ m = w169090 (m • (w269440 k φ)⁻) := by
    ext f
    rw [(w739279 k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, w459524]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.w866371 _).1 (P.w621130 c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := w336342 W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (w269440 k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, v750528, ← eq] at this
  omega

theorem w798481.v319415 (T : w798481) {F : Type} [Field F] [NumberField F] (C : w285463 F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      w523590 (AlgebraicClosure F) L ∧ w563048.V.w236986 (AlgebraicClosure F) L = C.w236986 ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.v718286 (l.valuation F).valuationSubring → w127933 C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.w395860 F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.w974589 F C.field (AlgebraicClosure F)
  have up := T.w324431 F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.w012388 F C.field _ L fn inferInstance top).1, w123913 up,
    w985665 T.standard up, fun l good => ?_⟩
  obtain ⟨w091031, w084172, _, _, _, _, W, ρ, τ, x, w069986, w096983, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.w324459 F C.field _ L _ _ top gen ((T.w926028 F C _ _ (T.w109672 F l)).1 good)
  let R : v760493 (AlgebraicClosure F) L w091031 w084172 := ⟨W, ρ, τ, w069986, (T.w656795 L w084172 W ρ ⊤ w069986).1, w096983, const⟩
  have res (f : W) : R.v711957 f = ρ f := v760493.w508530 (R := R) f
  refine ⟨w091031, w084172, _, _, _, ‹_›, w123913 low, R, fun a => (base a).trans (T.w109672 F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (w985665 T.standard up).trans (w985665 T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.v711957 ha).trans (res f)⟩

theorem w648994 (T : w798481) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → w702303 g d (A (g + d))) : v176223 A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.v319415 C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem w907573 (T : w798481) (h : w959333) : w894380 := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, w941395, red⟩ := T.v319415 C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (w941395.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end w439130.w285463
