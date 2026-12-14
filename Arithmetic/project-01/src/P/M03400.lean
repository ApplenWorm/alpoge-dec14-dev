import P.M34430
import P.M04459
import P.M45062

namespace w630365

open NumberField Module w864268 w439130.w611278.Dual w439130.w611278.w681870 CategoryTheory AlgebraicGeometry

def w864268.w914125 {K : Type} [Field K] (A : w864268 K) : w439130.w611278.w864268 K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def w316287 (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : w439130.w611278.w864268 K),
    w439130.w611278.w219925 K A.v777681 A.dim → ℝ → Prop) : Prop :=
  w990715 c fun {K _ A} P q C => A.v931964 ≠ 0 → IsDense (w324889 P) →
    ∀ m : w439130.w611278.w219925 K A.w914125.v777681 A.w914125.dim, m.v703907 →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.w914125 m H

theorem w864268.w966096.w914125 {K : w186652} [NumberField K] {A : w864268 K} {w} (h : A.w966096 w) :
    A.w914125.w428201 w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((w395860.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem w398622 {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (w757149 : w893907 c) (h : w988404 C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : w316287 c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := w757149 K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.w914125 S (fun w hw => (good w hw).w914125) f hf⟩
  change (A.v931964 / 2 + _ : ℝ) * _ + C A.v931964 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.v931964
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.v931964 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.v931964 (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def w888671 (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def w816745 : Prop := w316287 w888671 fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : w439130.w611278.w864268 L') [Algebra A.v777681 A'.v777681],
    w439130.w611278.w765773 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.v777681 A'.v777681) →
      ∀ 𝒩 : w611878 A' (𝓞 L'), 𝒩.w119823 ∨ IsProper 𝒩.hom →
        w249072 m (𝒩.w036980 (m.w876779 L' A'.v777681)) H

def w855815 : Prop :=
  w316287 w888671 fun K _ _ _ m H => m.w309385 ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem w977179.w050415 (h : w977179) : w816745 ∧ w855815 :=
  ⟨w398622 h.2.2.1 w439130.w276051.w395789.w570642 fun _ _ => by rw [w888671, add_zero],
    w398622 h.2.2.1 w439130.w276051.w395789.w139460 fun _ _ => by rw [w888671, add_zero]⟩

end w630365
