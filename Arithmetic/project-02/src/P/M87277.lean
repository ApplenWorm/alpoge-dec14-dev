import P.M40050

noncomputable section

namespace w439130.w902588.Height

open Module v581810
open scoped NNReal Classical

set_option linter.unusedVariables false

section w731238
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def v851782 {S : w753444 L} (M : w289150 Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : w877358 Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.v901826))

structure w785578 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : w877358 Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.v494659 (j - n * X.K x) q →
    b (v325187 X n x.v901826 x j q) * μ ^ (n + j) ≤ w460837 X n b q
  unit : ∃ s ∈ X.R 3 0, w460837 X 3 b s ≤ 1 ∧ b (v325187 X 3 x.v901826 x 0 s) * μ ^ 3 = 1

def w103443 {t : Ω} (C : v861911 L F t) (x : w877358 Ω F) (h : ℝ) : Prop :=
  ∃ μ : w267866 L t → ℝ≥0, (∀ b, w785578 C.X b.1 x (μ b)) ∧ v114827 (fun b => w553964 (μ b)) ∧ h = v463997 fun b => w553964 (μ b)

def v201174 {t : Ω} (C : v861911 L F t) (n : ℤ) (E : v211053 Ω F) : ℝ := w180682 (C.ν n) (C.X.R n (-E))

end w731238

def w007973 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : w877358 Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.v494659 (j - n * X.K x) q → b (v325187 X n x.v901826 x j q) * v851782 M X b x ^ (n + j) ≤ w460837 X n b q

def w767586 : Prop := ∀ (L : Type) [Field L] (S : w753444 L), S.w252693 → ∀ β : S.w931005,
  ∃ y ∈ S.w380327 3 0, y β.1 ≠ 0 ∧ β.2.v121985 (y β.1 * S.gen β ^ 3) = 0

def w921148 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ x : w877358 Ω F,
  ∃ s ∈ X.R 3 0, w460837 X 3 b s ≤ 1 ∧ b (v325187 X 3 x.v901826 x 0 s) * v851782 M X b x ^ 3 = 1

def w726479 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : w267866 L t → ℝ≥0), w092911 ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      v114827 fun b => w553964 (φ b)) ∧
    (v114827 (fun b => w553964 (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        w180682 ν W - w180682 ν (W ⊓ LinearMap.ker l) ≤ v463997 fun b => w553964 (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (v463997 fun b => w553964 (φ b)) ≤ w180682 ν W - w180682 ν (W ⊓ LinearMap.ker l)))

def w290107 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), w092911 ν W →
    w180682 ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → w961709 ν W a → w961709 ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → w961709 ν W' a → -a ≤ w180682 ν W - w180682 ν W' → w961709 ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → w961709 ν (Ω ∙ v) (-w525959 ν v)

def w154285 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, w103443 C x h

def w857821 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, w103443 C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    v201174 C n (Finsupp.single x (j : ℤ)) - v201174 C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def w151413 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, w103443 C x h → ∀ E ≥ (0 : v211053 Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ v201174 C n E - v201174 C n (E + Finsupp.single x 1)

def w234487 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, w103443 C x h → h ≤ 0 →
  C.w488808 ≤ 4 * w236986 Ω F * (w236986 Ω F - 1) * h

def v173046 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, w103443 C x h → η ≤ h) →
  ∀ E ≥ (0 : v211053 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.v957260 * η - c ≤ v201174 C n 0 - v201174 C n E ∧
    (0 ≤ η → ∀ a ≥ c, w961709 (C.ν n) (C.X.R n (-E)) a → w961709 (C.ν n) (C.X.R n 0) a)

def w204375 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : v211053 Ω F), E.v957260 = c * (2 * w236986 Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    v201174 C n 0 + (2 * n - 1) * (w236986 Ω F - 1) * w525959 (C.ν c) s ≤ v201174 C (c + n) E ∧
    ∀ a, w961709 (C.ν n) (C.X.R n 0) a → w961709 (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - w525959 (C.ν c) s)

def w399436 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, w103443 C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * w236986 Ω F - 2) * (w525959 (C.ν c) s + c * η) ≤ c * C.w488808

def w199237 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.w488808 ≤ (2 * c - 1) * (w236986 Ω F - 1) * (w525959 (C.ν c) s + 1)

def v798806 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.w488808 ∧ ∀ x h, w103443 C x h → 0 ≤ h

def w543186 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), w961709 (C.ν n) (C.X.R n 0) (ε * n + c)

def w663873 : Prop := w325526 → w792033 → w738162 → w186646 → w348560 → w089938 → w007973
def w016340 : Prop := w325526 → w792033 → w767586
def w469972 : Prop := w325526 → w792033 → w738162 → w186646 → w174967 → w767586 → w921148
def w297224 : Prop := w900823 → w726479
def w705270 : Prop := w900823 → w290107
def w701254 : Prop := w325526 → w900823 → w014104 → w277282 → w186646 → w007973 → w921148 →
  w726479 → w154285
def w928705 : Prop := w325526 → w900823 → w277282 → w186646 → w726479 → w857821
def w678471 : Prop := w325526 → w900823 → w277282 → w186646 → w726479 → w151413
def w250775 : Prop := w325526 → w277282 → w975497 → w290107 → w857821 → w234487
def w525265 : Prop := w325526 → w900823 → w277282 → w290107 → w154285 → w151413 → v173046
def w318098 : Prop := w325526 → w900823 → w277282 → w290107 → w204375
def w748844 : Prop := w975497 → v173046 → w204375 → w399436
def w587350 : Prop := w325526 → w900823 → w277282 → w975497 → w199237
def w971037 : Prop := w234487 → w399436 → w199237 → v798806
def w720307 : Prop := w900823 → w277282 → w290107 → v173046 → w204375 → w199237 → v798806 → w543186
def w571622 : Prop := w900823 → w975497 → w399436 → v798806 → w543186 → v204334

end w439130.w902588.Height
