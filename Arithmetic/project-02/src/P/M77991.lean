import P.M65519
import P.M42388
import P.M90037

noncomputable section
namespace w439130.v240138
open w563048.V IsLocalRing w327514
open scoped WithZero

theorem w327514.v511997 {F : Type} [Field F] {v : Valuation F ℤᵐ⁰} {y : F} (w253539 : y ≠ 0) (h1 : v y ≤ 1)
    (h2 : v y⁻¹ ≤ 1) : v y = 1 := by
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = v y * v y⁻¹ := by rw [← map_mul, mul_inv_cancel₀ w253539, map_one]
    _ ≤ v y * 1 := mul_le_mul_right h2 _
    _ = v y := mul_one _

theorem w327514.finish (h : w472578) {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L]
    [Algebra K L] [w523590 K L] {W : ValuationSubring K} (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → v921748 K L} (ν : w984841 W f Q) (c : w590459 W f) {x₀ x₁ : L} (hx₀ : x₀ ∈ w169090 c.D) (hx₁ : x₁ ∈ w169090 c.D)
    (m₀ : ∀ V ∈ w037300 W f, x₀ ∈ V.V) (m₁ : ∀ V ∈ w037300 W f, x₁ ∈ V.V) {α β : ResidueField W} (hα : α ≠ 1)
    (hβ : β ≠ 1) {τ : ∀ V : v005280 L W, v921748 (ResidueField W) V.v760515 → V.v760515}
    (hz : ∀ V ∈ w037300 W f, v527048 (c.E V) (spec ν V) (τ V) α β (V.v040221 x₀) (V.v040221 x₁)) :
    ∃ (η f' : L) (ν' : w984841 W f' Q),
      w269440 _ η + c.D = (w269440 _ f')⁻ ∧ w037300 W f' = w037300 W f ∧ ν'.N = ν.N ∧ ν'.w538610 = ν.w538610 ∧ ν'.w021741 ∧
        ∀ V ∈ w037300 W f, V.V.valuation η = 1 ∧ (w269440 (ResidueField W) (V.v040221 f'))⁻.degree = (c.E V).degree := by
  have hB := h.basic K L W hW
  have u0 : ∀ V ∈ w037300 W f, V.V.valuation x₀ = 1 := fun V hV => V.w341591.1 (hz V hV).2.2.1
  have w785338 : ∀ V ∈ w037300 W f, V.v040221 (x₁ / x₀) = V.v040221 x₁ / V.v040221 x₀ := fun V hV => V.w902229 (m₁ V hV) (u0 V hV)
  have mv : ∀ V ∈ w037300 W f, w492574 K V.V (x₁ / x₀) := fun V hV =>
    ((hB.2.2.1 V).2.2.1 _).2 (by rw [w785338 V hV]; exact (hz V hV).2.2.2.2.2.2.2)
  obtain ⟨V₀, w846249⟩ := (h.closure K L W hW f ν.tr).2.1
  have w069996 : Transcendental K (x₁ / x₀) := ((hB.2.2.1 V₀).2.2.2 _ (mv V₀ w846249)).1
  have x0 : x₀ ≠ 0 := fun e => w069996 (by rw [e, div_zero]; exact isAlgebraic_zero)
  have x1 : x₁ ≠ 0 := fun e => w069996 (by rw [e, zero_div]; exact isAlgebraic_zero)
  have un := v241572 h hW ν.tr c hx₀ hx₁ m₀ m₁ fun b hb => (hz b.1 hb).2.2.2.1 b.2
  have t0 := ((h.sections K L W hW f ν.tr).1 c).1
  have hl : ∀ U, w652623 W U → ¬ w492574 K U f → x₁ / x₀ ∈ v807956 W f U ∨ (x₁ / x₀)⁻¹ ∈ v807956 W f U := by
    intro U hU hm
    obtain ⟨a0, a1, e⟩ := un U hU hm
    have t := t0 U hU hm
    rcases e with e | e
    · left
      rw [show x₁ / x₀ = x₁ / c.t (v807956 W f U) * (x₀ / c.t (v807956 W f U))⁻¹ by field_simp]
      exact mul_mem a1 e
    · right
      rw [show (x₁ / x₀)⁻¹ = x₀ / c.t (v807956 W f U) * (x₁ / c.t (v807956 W f U))⁻¹ by field_simp]
      exact mul_mem a0 e
  have hc := w533346 h hW ν.tr w069996 hl mv
  have gen : ∀ P : v921748 K L, P.1 x₀ = WithZero.exp (c.D P) ∨ P.1 x₁ = WithZero.exp (c.D P) := by
    intro P
    obtain ⟨hU, hS⟩ := hB.2.2.2.2 P
    obtain ⟨a0, a1, e⟩ := un _ hU (hS f).1
    have t := t0 _ hU (hS f).1
    have le := ((h.w868155 K L W hW f ν.tr) _ hU).2.2.1
    have key : ∀ x, x ≠ 0 → x / c.t (v807956 W f (w404988 W P)) ∈ v807956 W f (w404988 W P) →
        (x / c.t (v807956 W f (w404988 W P)))⁻¹ ∈ v807956 W f (w404988 W P) → P.1 x = WithZero.exp (c.D P) := by
      intro x hx a b
      have v := v511997 (v := P.1) (div_ne_zero hx t) (((hS _).2.1.1 (le a)).1) (((hS _).2.1.1 (le b)).1)
      rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 t)] at v
      rw [v, P.w719894 t, c.w630204]
    exact e.imp (key x₀ x0 a0) (key x₁ x1 a1)
  refine ⟨x₀, x₁ / x₀, transfer h hW ν w069996 hc hl, (w246360 hx₀ hx₁ x0 x1 gen).symm, hc, rfl, rfl, ⟨?_, ?_⟩,
    fun V hV => ⟨u0 V hV, by rw [w785338 V hV]; exact (hz V hV).2.2.2.2.2.2.1⟩⟩
  · intro b hb
    have hb' : b ∈ ν.N ∨ b ∈ Set.range ν.w538610 := hb
    have hV : b.1 ∈ w037300 W f := by
      rcases hb' with e | ⟨j, rfl⟩
      · exact ν.on b e
      · exact ν.w256846 j
    obtain ⟨a, ha⟩ := residue_surjective (R := W) ((1 - β) / (1 - α))
    have a0 : residue W a ≠ 0 := by
      rw [ha]; exact div_ne_zero (sub_ne_zero.2 hβ.symm) (sub_ne_zero.2 hα.symm)
    refine ⟨a, ?_, ?_⟩
    · rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, not_lt] at a0
      exact le_antisymm (W.valuation_le_one a) a0
    · rw [b.1.w286203 (mv _ hV).1 ((b.1.above _).2 a.2), w785338 _ hV, b.1.w369072, ha]
      exact ((hz b.1 hV).2.2.2.2.1 b.2 ((w309092 ν).2 hb')).2.2
  · intro b hb
    rw [hc] at hb
    rw [w785338 _ hb]
    exact (hz b.1 hb).2.2.2.2.2.1 b.2

theorem w517577 (h : w472578) : w544233 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c hc
  classical
  have hB := h.basic K L W hW
  haveI := hB.1
  haveI := hB.2.1
  have w005232 := h.closure K L W hW f ν.tr
  let τ : ∀ V : v005280 L W, v921748 (ResidueField W) V.v760515 → V.v760515 := fun V P => V.v040221 (c.t (v782116.v807956 ⟨V, P⟩ f))
  have hτ : ∀ V ∈ w037300 W f, ∀ P, P.1 (τ V P) = WithZero.exp (c.E V P) := fun V hV P => by
    rw [P.w719894 (V.w341591.2 (c.unit ⟨V, P⟩ hV)), c.closed ⟨V, P⟩ hV]
  have st : ∀ V : v005280 L W, ∃ T : Finset (ResidueField W), V ∈ w037300 W f → ∀ α β, α ∉ T → β ∉ T → α ≠ β →
      α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, v527048 (c.E V) (spec ν V) (τ V) α β z₀ z₁ := fun V => by
    by_cases hV : V ∈ w037300 W f
    · haveI := (hB.2.2.1 V).1
      have e1 := w537335 ν V
      have e2 := hc V hV
      simp only [v005280.g] at e2
      obtain ⟨T, hT⟩ := w674535 h.w515110 h.w145569 (E := c.E V) (S := spec ν V) (τ := τ V) (fun P _ => hτ V hV P)
        (by omega)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h hV⟩
  choose T hT using st
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (insert 1 (w005232.1.toFinset.biUnion T))
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset (insert α (insert 1 (w005232.1.toFinset.biUnion T)))
  simp only [Finset.mem_insert, Finset.mem_biUnion, Set.Finite.mem_toFinset, not_or, not_exists, not_and] at hα hβ
  have fin : ∀ V : v005280 L W, ∃ z : V.v760515 × V.v760515, V ∈ w037300 W f → v527048 (c.E V) (spec ν V) (τ V) α β z.1 z.2 :=
    fun V => by
      by_cases hV : V ∈ w037300 W f
      · obtain ⟨z₀, z₁, hz⟩ := hT V hV α β (hα.2 V hV) (hβ.2.2 V hV) (Ne.symm hβ.1) hα.1 hβ.2.1
        exact ⟨(z₀, z₁), fun _ => hz⟩
      · exact ⟨(0, 0), fun h => absurd h hV⟩
  choose z hz using fin
  have hlift := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) fun V hV _ => by
    have e2 := hc V hV
    have : ν.v259673 V ≤ ν.w156835 V := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have : 0 ≤ ν.v259673 V := Nat.cast_nonneg _
    omega
  have glue : ∀ (s : ∀ V : v005280 L W, V.v760515) (a : ResidueField W), (∀ V ∈ w037300 W f, s V ∈ w169090 (c.E V)) →
      (∀ V ∈ w037300 W f, ∀ P ∈ spec ν V, P.ev (s V / τ V P) = a) → c.w650763 s := by
    intro s a hs ha
    refine ⟨hs, fun b b' hb hb' e => ?_⟩
    by_cases w917417 : b = b'
    · subst w917417; rfl
    · have ex := (h.exact K L W hW f m Q ν).2.1
      have n1 := (ex b b' hb hb' e w917417).1
      have w570428 := (ex b' b hb' hb e.symm (Ne.symm w917417)).1
      exact (ha b.1 hb b.2 ((w309092 ν).2 (.inl n1))).trans (ha b'.1 hb' b'.2 ((w309092 ν).2 (.inl w570428))).symm
  obtain ⟨x₀, hx₀, w539823⟩ := hlift (fun V => (z V).1) (glue _ (1 - α) (fun V hV => (hz V hV).1)
    fun V hV P hP => ((hz V hV).2.2.2.2.1 P hP).1)
  obtain ⟨x₁, hx₁, w075239⟩ := hlift (fun V => (z V).2) (glue _ (1 - β) (fun V hV => (hz V hV).2.1)
    fun V hV P hP => ((hz V hV).2.2.2.2.1 P hP).2.1)
  refine finish h hW ν c hx₀ hx₁ (fun V hV => (w539823 V hV).1) (fun V hV => (w075239 V hV).1) hα.1 hβ.2.1 (τ := τ)
    fun V hV => ?_
  rw [(w539823 V hV).2, (w075239 V hV).2]
  exact hz V hV

end w439130.v240138
