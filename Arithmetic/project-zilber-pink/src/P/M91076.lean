module
public import P.M92599
public import P.M16766

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

def w999350 (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : w131897 → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = v957874 (g 0) ![E₁, E₂] ∧
    L' = v957874 (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, w117678 p 0 (L ω) = u * w117678 p 0 (w339665 E₁ E₂ v ω)

omit [W.IsDense] in
theorem w530472 (h : ∀ i, ∀ μ ∈ v383305 p, a i μ = b i μ) : w255659 S n a = w255659 S n b := by
  have hc : ∀ m, w883580.v036057 p (a m - a (m + 1)) = w883580.v036057 p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp [w883580.v036057, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [w883580.v036057, hμ]
  funext E
  simp only [w255659, hc]

theorem w685585 (hb : w849085 n b) (he : w849085 n e)
    (hint : ∀ m, ∀ μ ∈ v383305 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') :
    w372404 S n b e E₁ E₂ v = w255659 S n b L ⊞₂ w255659 S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : w131897 → ZMod (p ^ 0)), w255659 S 0 c F = 0 := by
      intro c F
      simp [w255659, w381257]
    simp only [w372404, w501155, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', w557112⟩ := w008232 g hg E₁ E₂ v
  set X := w339665 E₁ E₂ v with w836095
  set Y := w734374 E₁ E₂ v with w850221
  have hXY : w369767 (v908891 X Y) := (w418397 hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := w278127 hXY 1 0
  obtain ⟨w644953, w829183⟩ := w278127 hXY 0 1
  have hα : IsUnit α := by
    apply w855368
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, w580187 (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply w169733
    have h := hu w644953
    rw [hL w644953, w829183.1, w829183.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, w580187 (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have w222809 : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ v383305 p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := w356145 S hb he 1 h1 hα.unit k hXY
  have w117233 : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      v957874 (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [w117233] at s1
  have w780414 : w369767 (v908891 Y (v957874 (g 0) ![E₁, E₂])) := by
    refine w369767.w461396 hXY fun ω ω' => ?_
    simp only [v908891, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, w222809] using h3
  have w525843 : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul w557112
  have h0 : ∀ m, ∀ μ ∈ v383305 p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := w356145 S he hb 0 h0 w525843.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) w780414
  have w534769 : (fun ω => (w525843.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * v957874 (g 0) ![E₁, E₂] ω) = v957874 (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * w222809
  rw [w534769] at s2
  show w255659 S n b X ⊞₂ w255659 S n e Y = _
  rw [← s1, w661912, ← s2, w661912]

end w883580.Cone
