import P.M94060

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def w065363 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω), v696127 L t →
    2 ≤ w236986 Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def w555332 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S → Finset S.w931005 → Prop) : Prop :=
  w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, w740853 X b M P → p L Ω F X b S M P

def w305099 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S →
      Finset S.w931005 → (S.w931005 → Fin ρ) → Prop) : Prop :=
  w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S) P w io,
    w740853 E.X b.1 M P → v976633 E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def v001272 : Prop := w555332 fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, w524132 X M n G) ∧ (S.v259673 = ∅ → ∀ n ≥ 3, ∃ G, w524132 X M n G)

def v722125 : Prop := w555332 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.w224517 β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.v494659 0 ((f - f') / M.gen X β)) → ∀ β : S.w931005, M.v β.1 (f / M.gen X β) ≤ 1

def w270327 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
  v696127 L t → 2 ≤ w236986 Ω F → ∀ (X : Frame Ω F) l k, w714403 L t X l k → ∀ (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S)
    P, w740853 X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.v129527 β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def w693077 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.v259673, ∀ c : Ω,
  M.par β * M.par (S.w224517 β) = algebraMap Ω F c → ∃ y y' : w877358 Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.v121985 (M.par β - M.par (S.w224517 β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.v129527 β, (∃ a' ∈ M.v129527 β, ∃ a'' ∈ M.v129527 β, a = M.par β * a' + M.par (S.w224517 β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.v494659 0 a →
      2 * c * X.v163401 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.w224517 β)))) = y''.val a

def w419139 : Prop := w555332 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ v976633 X b M P (fun i => ∑ j, m i j • η j) w io

def v819083 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (w877358 Ω F),
  (∀ y ∈ D, M.sp y ∉ S.v259673) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ w460837 X 2 b q.1) →
    ∃ c : w877358 Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def w481257 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, v249888 E M P io f lam

def w761229 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), w076961 d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.w224517 β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.v494659 0 ((a y.v901826 / X.D y.v901826 - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.v129527 β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.v129527 β ∧ M.gen X β * X.D o ∈ M.v129527 β

def w824666 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, v249888 E M P io f lam →
  ∃ c : L, w062374 E b M (t - algebraMap L Ω c) lam

def Span : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, w076709 M G → (∀ i, S.d i + 2 < w246623 M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ w210261 M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.v129527 β ∧ (β ∉ S.v259673 → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.v129527 β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.v129527 β)

def v156845 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.v259673, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.w931005 → F,
  (∀ β, q β = if β ∈ P ∨ S.w224517 β ∈ P then M.par β + ω * M.par (S.w224517 β) else 1) →
    w076709 M q ∧ ∀ i, -(S.val i : ℤ) ≤ w246623 M q i

def w336682 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, v249888 E M P io f lam →
  ∀ n G, w524132 E.X M n G → ∀ (σ : F) (a a' : S.w931005 → F), (∀ β, a β ∈ M.v129527 β ∧ a' β ∈ M.v129527 β ∧
    σ = G β * (a β * (w351761 M P β / M.gen E.X β) + a' β * (w351761 M P (S.w224517 β) / M.gen E.X (S.w224517 β)))) →
      ∃ w, ∀ β, v932501 E.X M P lam G β (w, σ) (a β) (a' β)

def w057440 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, v249888 E M P io f lam →
  ∀ n G, w524132 E.X M n G → ∀ τ, ∃ d, w997197 E.X M P τ lam G d

def w575321 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S →
      Finset S.w931005 → ℕ → Finset (w702225 Ω F ρ) → Prop) : Prop :=
  w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, v249888 E M P io f lam → w524132 E.X M n G →
    w062374 E b M (t - algebraMap L Ω c) lam → w997197 E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def w999830 : Prop := w575321 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => w668408 E n d

def w235537 : Prop := w575321 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, w165908 b V → w514595 t E b d V

def w263109 : Prop := w575321 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, w165908 b V → w411677 E d V

def w120454 : Prop := w575321 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ v142819 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, w353121 E.X b M P ξ ≤ y → w711897 E b d (∑ β ∈ P, M.v725453 β) y

def w454657 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.v259673, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.w931005 → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.w224517 β ∈ P → G β ≠ 0 ∧ G (S.w224517 β) / G β ∈ M.v129527 β ∧
    (∀ y, M.Over y β → y.v121985 (G β) = -(n * X.K y)) ∧
    (w143334 M β).valuation q = (w143334 M β).valuation (G β * M.par β ^ k)) →
      w218967 X (fun y => ∑ β ∈ P with M.Over y β, M.v725453 β / 2) n q ≤ k * ∑ β ∈ P, M.v725453 β

def w337177 : Prop := w575321 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, v028199 t E n b d μ 𝒱 (∑ β ∈ P, M.v725453 β)

def w852008 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.v157470 m).Is L t (fun i => ∑ j, m i j • η j) ξ

def v818345 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : w267866 L t) d y, w767388 L t (E.v157470 m) n b.1 d y → w767388 L t E n b.1 (d.image (w702225.v157470 m)) y

def w184612 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S) P n G
  y, w740853 E.X b.1 M P → w524132 E.X M n G → w353121 E.X b.1 M P ξ ≤ y → ∃ d, w767388 L t E n b.1 d y

def w187602 : Prop := w032377 → w606030 → v001272
def w008567 : Prop := w032377 → w606030 → v001272 → v722125
def w470850 : Prop := w032377 → w606030 → w270327
def w529741 : Prop := w032377 → w606030 → w693077
def w436139 : Prop := w032377 → w606030 → w693077 → w419139
def w815939 : Prop := w032377 → w606030 → v819083
def w371878 : Prop := w032377 → w606030 → w693077 → v819083 → w481257
def w656858 : Prop := w032377 → w606030 → w761229
def w560640 : Prop := w032377 → w606030 → v722125 → w761229 → w824666
def w556550 : Prop := w032377 → w606030 → w761229 → Span
def w132177 : Prop := w032377 → w606030 → v156845
def w894571 : Prop := w032377 → w606030 → w336682
def w401250 : Prop := w032377 → w606030 → v001272 → Span → v156845 → w336682 → w057440
def w601893 : Prop := w032377 → w606030 → w270327 → w999830
def w134663 : Prop := w032377 → w606030 → w270327 → w235537
def w987383 : Prop := w032377 → w606030 → w263109
def w652982 : Prop := w032377 → w120454
def w756211 : Prop := w032377 → w606030 → w454657
def w053037 : Prop := w032377 → w606030 → w270327 → w454657 → w337177
def w867477 : Prop := w032377 → w852008
def w700207 : Prop := w032377 → v818345

theorem w995867 (h1 : w419139) (h2 : w481257) (h3 : w824666) (h4 : w057440) (h5 : w999830)
    (w911673 : w235537) (h7 : w263109) (w376869 : w120454) (w004267 : w337177) (w754179 : w852008) (w206190 : v818345) :
    w184612 := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have w745764 := w754179 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, w575321 p → p L Ω F t ρ r (E.v157470 m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k w004267
  exact ⟨_, w206190 L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k w911673, k h7, (k w376869).1⟩, _, μ, 𝒱, (k w376869).2 y hy, hμ⟩⟩

end w439130.w893729.v024315
