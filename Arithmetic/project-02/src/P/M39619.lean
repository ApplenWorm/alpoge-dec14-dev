import P.M84505
import P.M83612
import P.M86093

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open w285463 w285463.v861911 w285463.v296206 w478512 w334035

namespace w709609

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L]

theorem w115411 (d : Derivation K L L) (P : v921748 K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.w622521
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.v121985 v, P.v121985 v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.w719894 v0, ← exp_zsmul]
    simp
  have w579066 : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (w425345 P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (w866409 P).le).trans (w910817 d P hw.le)

theorem v818318 {d : Derivation K L L} (hd : d ≠ 0) (P : v921748 K L) {κ a : L} (w450000 : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.v121985 τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have w568829 : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (w910817 d P hf)) ((q _ _).2 (h₁ _ (w866409 P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 w450000).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, w568829]
  refine ⟨fun v w573381 => ?_, fun c v => (w115411 d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (w910817 d P w573381)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.w622521.1, P.w719894 (div_ne_zero_iff.1 w450000).2, exp_le_exp, neg_le_neg_iff]
    exact (P.v456744 (div_ne_zero_iff.1 w450000).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (w985506 hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.v265048 E m) :
    Nonempty (P.v265048 K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := w018588 (E' := K) σ.C
  exact ⟨w779844 σ e hp he⟩

end w709609
open w709609

theorem w268032 (h : w751822) : w692647.w192698 := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.v838020 ∧ Nonempty (P.v265048 K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(w578598 F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : w523590 K C.field := ⟨(w519636.w878208 K C).1⟩
  obtain ⟨t, i, hi, w512847, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.w690660 Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := w417621.w459871 C
  have off : x.v903378 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).v903378 ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.w915741 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (w512847 ▸ e))
  obtain ⟨π, πi, hπ⟩ := w718779 C
  obtain ⟨ι, h1, h2, h3⟩ := w049560.w038380 F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.w600129 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : v921748 K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (w967141 w519636 _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v w573381 => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [w858492 h.closure (w395860 K C).2.2.1, ((w519636.w842758 F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((w049560.w018069 K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := w519636.w878208 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, w425345 Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.w319933 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((v818318 hd Q s.1 m₁ h₁ h₂).1 v w573381))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.w319933 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((v818318 hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (w512847.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (v818318 hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (w512847.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(w985506 hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end w439130.v240138.w692647
