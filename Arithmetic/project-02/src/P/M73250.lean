import P.M34391

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def w106247 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → p L Ω t

def v354363 : Prop := w106247 fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : w267866 L t, w165908 b.1 V) ∧ ∀ b : w267866 L t, w165908 b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def w927436 : Prop := w821214 fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def w062003 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : w877358 Ω F, (∀ f, f ∈ w312554 x b ↔ x.v494659 0 f ∧ b (x.val f) ≤ 1) ∧ w165908 b (w312554 x b) ∧ w165908 b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.v129527 β, a ∈ w312554 x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ w143334 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.v494659 0 (M.red β.1 f)) ∧ w165908 b (w143334 M β) ∧
    (∀ a, a ∈ M.v129527 β ↔ ∀ V, w165908 b V → (∀ a' ∈ M.v129527 β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.v129527 β, a ∈ w143334 M β ∧ M.ev (S.w224517 β) a = M.ev β a ∧ (a⁻¹ ∈ w143334 M β → a⁻¹ ∈ M.v129527 β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.v129527 β)

def w615998 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, w165908 b V → ∃ β, ∀ a ∈ M.v129527 β, a ∈ V

def w445608 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, w076709 M G →
  (∀ x β, M.Over x β → w157548 M G x = -x.v121985 (G β)) ∧ (∀ β : S.w931005, w203214 M G β.1 β.2 = -M.v276258 Ω β (G β) ∧
    w203214 M G (S.w224517 β).1 (S.w224517 β).2 = -M.v276258 Ω (S.w224517 β) (G β) ∧
    w422934 M G β.1 = M.v β.1 (G β) ∧ w422934 M G (S.w224517 β).1 = M.v (S.w224517 β).1 (G β)) ∧ (∀ i, w422934 M G i ≠ 0) ∧
  (∀ φ, φ ∈ w210261 M G ↔ φ ∈ w169090 Ω (w157548 M G) ∧ w901410 M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, w901410 M G (c • φ) = b c * w901410 M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → v885827 b (w901410 M G) W

def w358843 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, w076709 M G → (w157548 M G).v957260 = ∑ i, w246623 M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.v276258 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.v276258 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = w246623 M G i) ∧
  ∀ φ ∈ w210261 M G, ∀ i, M.v i φ = w422934 M G i → 0 ≤ w246623 M G i

def w111017 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → w076709 M (fun _ => f) ∧ w157548 M (fun _ => f) = -v964276 Ω f ∧ ∀ i, w246623 M (fun _ => f) i = 0) ∧
  ∀ G, w076709 M G → (∀ n : ℤ, w076709 M (G ^ n) ∧ w157548 M (G ^ n) = n • w157548 M G ∧
      ∀ i, w203214 M (G ^ n) i = n • w203214 M G i ∧ w246623 M (G ^ n) i = n * w246623 M G i ∧ w422934 M (G ^ n) i = w422934 M G i ^ n) ∧
    (∀ G', w076709 M G' → w076709 M (G * G') ∧ w157548 M (G * G') = w157548 M G + w157548 M G' ∧
      ∀ i, w203214 M (G * G') i = w203214 M G i + w203214 M G' i ∧ w246623 M (G * G') i = w246623 M G i + w246623 M G' i ∧
        w422934 M (G * G') i = w422934 M G i * w422934 M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.v129527 β ∧ G β / G' β ∈ M.v129527 β) → w076709 M G' ∧ w157548 M G' = w157548 M G ∧
      w203214 M G' = w203214 M G ∧ w422934 M G' = w422934 M G ∧ w210261 M G' = w210261 M G

def w370688 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M =>
  (w076709 M (M.gen X)⁻¹ ∧ w157548 M (M.gen X)⁻¹ = X.K ∧
    ∀ i, w246623 M (M.gen X)⁻¹ i = S.d i ∧ w422934 M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : v211053 Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.v259673) → ∃ G, w076709 M G ∧ w157548 M G = E ∧ w203214 M G = M.push E ∧
    (∀ i, w422934 M G i = 1) ∧ ∀ β ∈ S.v259673, G β = 1

def w768047 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.w931005 → ℤ) (G : S.w931005 → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.v259673, w553964 (b (s (S.w224517 β).1)) - w553964 (b (s β.1)) = k β * M.v725453 β) →
  (∀ β, G β = s β.1 • if β ∈ S.v259673 then M.par β ^ k β else 1) → w076709 M G ∧ w157548 M G = 0 ∧
    ∀ i, w422934 M G i = b (s i) ∧ w246623 M G i = -∑ β ∈ S.v259673 with β.1 = i, k β

def v288449 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (w : S.w931005 → ℚ) (e : S.ι → ℚ), S.w591428 →
  (∀ β ∈ S.v259673, 0 < w β ∧ w (S.w224517 β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.v259673 with β.1 = i, w β * (h β.1 - h (S.w224517 β).1) = e i

def w471573 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ w076709 M G ∧ w157548 M G = 0 ∧ ∀ i, w246623 M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), w076709 M G ∧ w157548 M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + w246623 M G i

def w446596 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, w076709 M G → w885911 M G T →
  w169090 Ω (X.K - w157548 M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ w143334 M β) →
    (∀ β ∈ S.v259673, M.ev β (h β.1 / G β) = M.ev (S.w224517 β) (h (S.w224517 β).1 / G β)) →
      ∃ φ ∈ w210261 M G, ∀ i, M.v i (φ - h i) < w422934 M G i

def w926472 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, w076709 M G → w885911 M G T →
  ∀ h : S.w931005 → F, (∀ β, (h (S.w224517 β) - h β) / G β ∈ M.v129527 β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ w422934 M G i) → {x : w877358 Ω F | ¬x.v494659 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.v129527 β

def w090445 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, v211053 L (S.K i)) (a : S.w931005 → F),
  w076709 M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).v957260 < w246623 M G i) →
  (∀ β, a β / G β ∈ M.v129527 β ∧ a (S.w224517 β) = a β) → ∃ φ ∈ w210261 M G,
    ∀ β : S.w931005, β.2.v494659 (n β.1 β.2 + S.w426872 β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def w695740 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, w076709 M G → ∀ β,
  ((∀ i, S.d i + 1 < w246623 M G i) → ∃ φ ∈ w210261 M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < w246623 M G i) → ∃ φ ∈ w210261 M G, β.2.v121985 (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.v259673 → (S.w224517 β).2.v494659 2 (M.red (S.w224517 β).1 (φ / G β))))

def v160468 : Prop := w106247 fun L Ω _ _ _ t => ∀ ψ : w267866 L t → ℝ, v114827 ψ → 0 < v463997 ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + w553964 (b.1 a)

def w472617 : Prop := w106247 fun L Ω _ _ _ t => v114827 (fun b : w267866 L t => w553964 (max 1 (b.1 t))) ∧
  v463997 (fun b : w267866 L t => w553964 (max 1 (b.1 t))) = -1 ∧
  ∀ φ : w267866 L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → v114827 (fun b => w553964 (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def w282735 : Prop := w106247 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V), w092911 ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def v234420 : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ w502884 G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ w502884 G V

def w631523 : Prop := w357362 fun L Ω F _ _ _ _ _ t => ∀ (C : v861911 L F t) (Φ : Finset F),
  (∃ C' : v861911 L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : w267866 L t) w z, w549286 b.1 w z → ∃ N : v752461 L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.w492574 γ b → ∀ f, w (C.ρ γ f) = w f

def w834939 : Prop := w357362 fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    w181039 fun b : w267866 L t => ∀ w, w549286 b.1 w x → w430315 b.1 w e

def w103285 : Prop := w357362 fun L Ω F _ _ _ _ _ t => ∀ (C : v861911 L F t) (N : v752461 L t) (ν : w267866 L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, v885827 b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.w492574 γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  w181039 (fun b => ∃ w, w549286 b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → w092911 ν W

def w797627 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, w549286 b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.v129527 β ∨ u⁻¹ ∈ M.v129527 β

def w411826 : Prop := w423212 fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : w753444 L) (M : w289150 Ω F S),
  w887255 X b M ∧ w077896 M Φ ∧ ∀ u ∈ Φ, ∀ w, w549286 b w u → ∃ i, M.v i = w

def w001052 : Prop := w357362 fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  w181039 fun b : w267866 L t => ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 X b.1 M ∧ w077896 M Φ ∧ Subsingleton S.ι ∧
    ∀ w, w549286 b.1 w X.x ↔ ∃ i, M.v i = w

def w572412 : Prop := w357362 fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : v420879 L F t, w731189 𝒜 X Φ

def w694117 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ B, w706670 L t x B → ∀ D N : v445937 K,
  (∀ (N' : v445937 K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, v893965 N V u ∧ v893965 N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : w267866 L t → ℝ, v114827 ψ → (∀ b, ∃ c : Ω, w553964 (b.1 c) = -ψ b ∧ ∀ V, w165908 b.1 V → v893965 N V (algebraMap Ω K c)) →
    B D N = v463997 ψ * B D (v892529 K t)

def w404925 : Prop := w032377 → v354363
def w047982 : Prop := w032377 → w927436
def w217064 : Prop := w032377 → w062003
def w921503 : Prop := w032377 → v354363 → w927436 → w062003 → w615998
def w995391 : Prop := w032377 → w062003 → w445608
def w798452 : Prop := w032377 → w062003 → w445608 → w358843
def w081163 : Prop := w032377 → w062003 → w445608 → w111017
def w680916 : Prop := w032377 → w062003 → w445608 → w370688
def w147819 : Prop := w032377 → w062003 → w445608 → w768047
def w723936 : Prop := v288449
def w196104 : Prop := w032377 → w111017 → w768047 → v288449 → w471573
def w672904 : Prop := w032377 → w062003 → w445608 → w358843 → w111017 → w446596
def w225793 : Prop := w032377 → w062003 → w445608 → w446596 → w926472
def w565801 : Prop := w032377 → w062003 → w445608 → w358843 → w446596 → w090445
def w640535 : Prop := w032377 → w062003 → w445608 → w090445 → w695740
def w386212 : Prop := w032377 → v160468
def w779471 : Prop := w032377 → w472617
def w991824 : Prop := w032377 → w472617 → w282735
def w933725 : Prop := v234420
def w416133 : Prop := w032377 → w631523
def w076377 : Prop := w032377 → w834939
def w802451 : Prop := w032377 → w834939 → w103285
def w956653 : Prop := w032377 → w062003 → w797627
def w166987 : Prop := w032377 → w797627 → w411826
def w527267 : Prop := w032377 → w834939 → w797627 → w001052
def w101337 : Prop := w032377 → w631523 → w411826 → w001052 → w572412
def w023863 : Prop := w032377 → v354363 → v160468 → w472617 → w694117

end v084879

structure w606030 : Prop where
  under : v084879.v354363
  rings : v084879.w062003
  centre : v084879.w615998
  one : v084879.w445608
  deg : v084879.w358843
  mul : v084879.w111017
  w906912 : v084879.w370688
  vertical : v084879.w768047
  w936423 : v084879.w471573
  w069986 : v084879.w446596
  w233169 : v084879.w926472
  w515110 : v084879.w090445
  w649625 : v084879.w695740
  w404988 : v084879.v160468
  w607319 : v084879.w472617
  w945019 : v084879.w282735
  w946033 : v084879.v234420
  w393974 : v084879.w631523
  w151474 : v084879.w834939
  w057009 : v084879.w103285
  w882378 : v084879.w797627
  w242880 : v084879.w411826
  w853601 : v084879.w001052
  atlas : v084879.w572412
  w118672 : v084879.w694117

end w439130.w893729
