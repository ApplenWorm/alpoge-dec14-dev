import P.M76460
import P.M11548

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section w731238

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure w140551 (E : Ext Ω F ρ r) (N : v752461 L t) (j : (Ω ≃ₐ[N.1] Ω) → w205338 Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.v414455 L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : v752461 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def w953472 {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, w220534 Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (w702225 Ω F ρ))

def w930378 : v445937 K := v500975 (algebraMap F K ∘ fun i : d => i.1.s)

def w809109 : v445937 K := (1 / 3 : ℚ) • (v500975 (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • v892529 K t)

def v516306 : v445937 K := w930378 K d + w809109 t K E - v500975 (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def w133511 (n : ℤ) (z : w267866 L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, v148612 t E b.1 d μ ∧ w218967 E.X μ n q ≤ z b

end w731238

def w510811 (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [w030724 Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    v696127 Ω (algebraMap F K E.X.x) → ∀ B, w706670 L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def v232698 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → w076961 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → w076561 C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def v251379 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  v696127 Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', w053146 L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def w789697 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : v752461 L t,
  ∃ (N : v752461 L t) (j : _), N₀.1 ≤ N.1 ∧ w140551 E N j

def w747720 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.v414455 L t j → ∀ (b b' : w267866 L t) n d,
  b.w492574 j.τ b' → (w042895 L t E n b'.1 d → w042895 L t E n b.1 (d.image (w702225.v481252 j))) ∧
    ∀ z y, w711897 E b'.1 d z y → w711897 E b.1 (d.image (w702225.v481252 j)) z y

def w975222 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.v414455 L t j → ∀ (b b' : w267866 L t) n d μ 𝒱 z,
  b.w492574 j.τ b' → v028199 t E n b'.1 d μ 𝒱 z → ∃ μ' w218542, v028199 t E n b.1 (d.image (w702225.v481252 j)) μ' w218542 z ∧
    ∀ (k : ℤ) q, q ≠ 0 → w218967 E.X μ' k (j.σ q) = w218967 E.X μ k q

def v858877 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) n d d' y, w767388 L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ v441415 b.1 d i) → w767388 L t E n b.1 d' y

def w816080 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) n d y (c : Ω), c ≠ 0 →
  w767388 L t E n b.1 d y → w767388 L t E n b.1 (d.image (w702225.w942729 c)) y

def v992012 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : w267866 L t) n d d', w042895 L t E n b₀.1 d →
  w668408 E n d' → ∃ A : Finset Ω, ∀ (b : w267866 L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', v441415 b.1 (d.image (w702225.w942729 c)) (i.w942729 c')

def w379938 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, w668408 E n d → w181039 fun b : w267866 L t =>
  v142819 b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ w711897 E b.1 d 0 0 ∧ (∀ v ∈ v142819 b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  v028199 t E n b.1 d 0 ∅ 0 ∧ ∀ V, w165908 b.1 V → w592866 d V ≠ 0 ∧ v458770 d V ≠ 0 ∧
    v458770 d V ^ 3 * w731930 t E V = w592866 d V ^ 3 * E.l.sup V.valuation

def w712604 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : w267866 L t) n d, w042895 L t E n b₀.1 d →
  w181039 fun b : w267866 L t => w042895 L t E n b.1 d

def w198344 : Prop := w106247 fun L Ω _ _ _ t => ∀ (I : Type) (N : v752461 L t) (w942729 : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : w267866 L t → Finset I → Prop) (dom : w267866 L t → Finset I → I → Prop),
  (∀ i, ∃ N' : v752461 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.w492574 γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → w181039 fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (w942729 c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (w942729 c)) (w942729 c' i)) → ∃ d, ∀ b, p b d

def w982565 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : w267866 L t, ∃ (S : w753444 L) (M : w289150 Ω F S), w740853 E.X b.1 M ∅) ∧ w181039 fun b : w267866 L t =>
    ∃ (S : w753444 L) (M : w289150 Ω F S), w740853 E.X b.1 M ∅ ∧ S.v259673 = ∅ ∧ w353121 E.X b.1 M ∅ ξ ≤ 0

def v419420 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : w267866 L t → ℝ) (ε : ℝ), v114827 φ →
  (∀ b, w767491 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : w267866 L t → ℝ) (n : ℕ), v114827 y ∧ v463997 y ≤ v463997 φ + ε ∧
    ∀ b, ∃ d, w767388 L t E n b.1 d (y b)

def w854257 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : w267866 L t → ℝ) n, v114827 y →
  (∀ b, ∃ d, w767388 L t E n b.1 d (y b)) → ∃ d, ∀ b, w767388 L t E n b.1 d (y b)

def w113691 : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, w953472 L Ω s p → ∃ l : ι → L, p (∑ i, w220534 Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      w953472 L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def w181940 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ w574403 Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, w668408 E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ w574403 Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ w574403 Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def w710469 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : w267866 L t → ℝ) (n : ℕ) d, v114827 z →
  (∀ b, w767388 L t E n b.1 d (y b)) → (∀ b z', w711897 E b.1 d z' (y b) → z' ≤ z b) →
    w953472 L Ω (fun i : d => i.1.g.2) (w133511 L t E d (n + 1) z) ∧ w953472 L Ω (fun i : d => i.1.s) (w133511 L t E d n 0) ∧
      w953472 L Ω (fun q : E.l => q.1) (w133511 L t E d 3 0)

def w551207 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, w668408 E n d → ∀ y : w877358 Ω F,
  ∃ ψ : w267866 L t → ℝ, v114827 ψ ∧ 3 * v463997 ψ = 3 * v818239 L (fun i : d => i.1.s) t y + v818239 L (fun q : E.l => q.1) t y -
    E.k - 3 * v818239 L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, v148612 t E b.1 d μ → ψ b ≤ μ y

def w872811 : Prop := w510811 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, w668408 E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : w267866 L t → ℝ), s ≠ 0 → w574403 Ω s = k • E.X.K → v114827 z → w953472 L Ω s (w133511 L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (v516306 t K E d) (v500975 (algebraMap F K ∘ s)) ≤ v463997 z

def w743105 : Prop := w510811 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => w081366 L Ω B (w809109 t K E) ∧
  B (v892529 K t) (v892529 K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (v892529 K t) (w809109 t K E) = 2 * w236986 Ω F - 2

def w403728 : Prop := w510811 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : v861911 L F t, C.X = E.X →
  C.w488808 ≤ finrank Ω⟮E.X.x⟯ F * B (w809109 t K E) (w809109 t K E)

def v651840 : Prop := w510811 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : w267866 L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : w267866 L t, w042895 L t E n b.1 d) → w092911 ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ v142819 b.1 d) →
    w618655 L Ω (v516306 t K E d) ∧ ∃ G, w681938 A A' E.κ ν (w410163 d) G (w930378 K d) (w809109 t K E) (v516306 t K E d)

def w562726 : Prop := w510811 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : w267866 L t → ℝ) (k : ℕ), w668408 E n d →
  v114827 z → w618655 L Ω (v516306 t K E d) → w953472 L Ω (fun i : d => i.1.g.2) (w133511 L t E d (n + 1) z) →
  w953472 L Ω (fun i : d => i.1.s) (w133511 L t E d n 0) → w953472 L Ω (fun q : E.l => q.1) (w133511 L t E d 3 0) →
    w306008 L t B (w930378 K d + (k : ℚ) • v892529 K t) (w809109 t K E) (v516306 t K E d) (v463997 z / finrank Ω⟮E.X.x⟯ F)

def w724279 : Prop := w032377 → w606030 → v232698
def w440289 : Prop := w032377 → v251379
def w450631 : Prop := w032377 → w789697
def w506305 : Prop := w032377 → w747720
def w610016 : Prop := w032377 → w975222
def w177684 : Prop := w032377 → v858877
def w245073 : Prop := w032377 → w816080
def w959243 : Prop := w032377 → w606030 → w181940 → v992012
def w906917 : Prop := w032377 → w606030 → w181940 → w379938
def w659582 : Prop := w032377 → w606030 → w181940 → w379938 → w712604
def w171228 : Prop := w032377 → w198344
def w758971 : Prop := w032377 → w606030 → w982565
def w692673 : Prop := w032377 → v001272 → w184612 → w789697 → w747720 → w975222 → w982565 → v419420
def w248943 : Prop := w032377 → w789697 → w747720 → w975222 → v858877 → w816080 → v992012 → w379938 → w712604 → w198344 →
  w854257
def w333951 : Prop := w113691
def w175015 : Prop := w032377 → w181940
def w880216 : Prop := w032377 → w789697 → w975222 → w379938 → w113691 → w181940 → w710469
def w255694 : Prop := w032377 → w606030 → w181940 → w551207
def w108995 : Prop := w032377 → w113691 → w181940 → w551207 → w872811
def w151653 : Prop := w032377 → w606030 → w181940 → w743105
def w910892 : Prop := w032377 → w606030 → w270327 → w982565 → w181940 → w743105 → w403728
def w623913 : Prop := w032377 → w606030 → w737261 → w181940 → w379938 → v651840
def w536652 : Prop := w032377 → v251379 → w181940 → w872811 → w743105 → w403728 → w562726

end w439130.w893729.v024315
