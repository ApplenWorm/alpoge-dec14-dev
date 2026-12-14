import P.M21913
import P.M70465
import P.M76024

noncomputable section

namespace w439130.w902588

open Module IntermediateField
open scoped NNReal Classical

def w460624 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
    v861911 L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
    v696127 L t → 2 ≤ w236986 Ω F → ∀ C : v861911 L F t, p L Ω F t C

def w381578 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
    v696127 L t → 2 ≤ w236986 Ω F → ∀ (X : Frame Ω F) (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S),
      w887255 X b.1 M → p L Ω F X b.1 S M

def w290191 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ C.w746031 b M) ∧ w181039 C.w767388 ∧
  w181039 fun b : w267866 L t => ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ ∀ i, w549286 b.1 (M.v i) C.X.x

def v381901 : Prop := w381578 fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.w591428

def w740959 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
  v696127 L t → ∀ (b : w267866 L t) (w : Valuation F ℝ≥0) (z : F), w549286 b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → v885827 b.1 w W) ∧
    ∃ (S : w753444 L) (V : w815563 F S), w398337 b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def w014104 : Prop := w460624 fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ S.w252693 ∧ C.w746031 b M

def w566830 : Prop := w381578 fun _ _ _ _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, ∀ η > 0,
  ∃ m x y c A, w915408 X b M β η m x y c A

def w738162 : Prop := w381578 fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.w785338 X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.v121985 (M.gen X β) = X.K x) ∧
  (∀ β, M.w393737 X (-1) β.1 (M.gen X β) = 1 ∧ M.w393737 X (-1) (S.w224517 β).1 (M.gen X β) = 1 ∧
    β.2.v121985 (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, w460837 X n b q = Finset.univ.sup fun i => M.w393737 X n i q) ∧
  (∀ (n : ℤ) (E : v211053 Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.v259673) →
    (∀ q ∈ X.R n E, (∀ i, M.w393737 X n i q ≤ 1) → M.w785338 X n q ∈ S.w380327 n (M.push E)) ∧
    (finrank L (S.w380327 n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.w380327 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.w393737 X n i q ≤ 1) ∧ M.w785338 X n q = y))

def w527604 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (n : ℤ) (E : ∀ i, v211053 L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.v259673, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ w236986 L (S.K i) = 0 ∧ 0 ≤ (E i).v957260) →
  (∀ β ∈ S.v259673, β.1 ∈ T → (S.w224517 β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).v957260) →
    Module.Finite L (S.w380327 n E) ∧ 2 * (finrank L (S.w380327 n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).v957260)

def w277282 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  w092911 (C.ν n) (C.X.R n 0) ∧ w092911 (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ v801307 C.N (C.ν n) e ∧ v801307 C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def v436139 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, w076961 d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, w076961 d a → ∀ q : X.R 2 0, w076561 X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, w076961 d a ∧ ∀ P : w877358 Ω F, P.v494659 0 (a P.v901826)) ∧
    (w546972 X → ∀ y : w877358 Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), w076961 d a ∧ y.v121985 (a y.v901826) = -1 ∧
      ∀ P : w877358 Ω F, P ≠ y → P.v494659 0 (a P.v901826)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def w723051 : Prop := w460624 fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, w076961 d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.w767388 b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (w076561 C.X a q) ≤ C.ν 2 b q

def w961780 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (b : w267866 L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, w553964 (b.1 c) = ρ * w553964 (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def w975497 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C =>
  v114827 (fun b : w267866 L t => delta L C.X b.1) ∧
  (∀ (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M → S.w252693 → delta L C.X b.1 = M.v333875) ∧
  ∀ n ≥ (2 : ℤ), w180682 (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.w488808

def v204334 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.w488808 ∧ 0 ≤ C.v426578 ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), w961709 (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * w236986 Ω F - 2) * w525959 (C.ν n) q ≤ n * C.w488808

def w324035 (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 X b M ∧ S.w252693 ∧
  ((∃ τ : S.w931005 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.w076362 with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.w076362, (2 * τ β - τ β ^ 2) * M.v113546 β / 2) ∨
  ∃ β ∈ S.w076362, w236986 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.v113546 β)

def v494048 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ w236986 Ω F → w546972 C.X →
  ∀ p : w267866 L t → ℝ, v114827 p → (∀ b, w324035 L C.X b.1 (p b)) → v463997 p ≤ (1 + 1 / 1000) * C.w488808 + C.v426578 / 1000

structure w251271 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : v861911 L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * w236986 Ω F
  w578634 : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  w023256 : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : w076961 d₀ a₀ ∧ ∀ i, w076961 (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, w076561 C.X a₀ q = 0 → (∀ i, w076561 C.X (a i) q = 0) → q = 0

def v752461.v745273 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : v752461 L t) : ℝ :=
  v463997 (fun b : w267866 L t => 1 - b.v791575 N) - 2

def v028199 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ w236986 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, w251271 C d₀ d a₀ a → 0 ≤ C.N.v745273 ∧ C.w488808 ≤ 20 * C.N.v745273 ∧
    -(10 ^ 18 * C.N.v745273) ≤ w180682 (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ w076561 C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, w076561 C.X a₀ q = 0 → b.1 (w076561 C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ w236986 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, w251271 C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    w236986 Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def v475981 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    v696127 L t → ∀ (N : v752461 L t) (φ : w265185 Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end w439130.w902588
