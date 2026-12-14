import P.M24724

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure v119115 : Prop where
  k : w032377
  w265582 : w606030
  gen : w737261
  w488897 : w987889
  w529383 : w766327
  w630835 : w882203
  flags : w662055
  w881442 : w241845
  w225906 : w459188
  w287394 : w540232
  thin : w615236
  flag : w147634
  w018851 : w239289
  twist : v001272
  w016175 : w270327
  mean : w693077
  adapted : w419139
  frames : w481257
  w022751 : w824666
  span : Span
  ideal : v024315.v156845
  w721986 : w057440
  w745534 : w999830
  zeros : w454657
  w486707 : w852008
  w370779 : v232698
  closure : v251379
  w929870 : w789697
  w914355 : w975222
  bounded : v024315.v992012
  w262378 : w379938
  glue : w198344
  w312279 : w982565
  w251863 : w113691
  w574403 : w181940
  w038159 : w743105
  w281403 : w403728
  vert : w562726

def w534390 : Prop := w555332 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.w698470 b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, v494048 b M P ω N k

def w769332 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, v494048 b M P ω N k →
  ∃ la, w644832 b M P ω io la

def w177257 : Prop := w555332 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.w931005 → ℕ), 0 < N → w524132 X M N G →
  (∀ β, k (S.w224517 β) = k β) → (∀ β, k β ≤ N) → w524132 X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.w931005 → F,
    (∀ β, q β = if β ∈ P ∨ S.w224517 β ∈ P then M.par β + ε * M.par (S.w224517 β) else 1) →
      w076709 M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < w246623 M (fun β => G β ^ N * q β ^ k β) i

def w111917 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L} (M : w289150 Ω F S)
    (P : Finset S.w931005) (G : S.w931005 → F) (k : S.w931005 → ℕ) : Prop := w076709 M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.w931005 → F, (∀ β, q β = if β ∈ P ∨ S.w224517 β ∈ P then M.par β + ε * M.par (S.w224517 β) else 1) →
    w076709 M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < w246623 M (fun β => G β * q β ^ k β) i

def v405171 : Prop := w555332 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, w111917 M P G k →
  (∃ J : Finset F, ∀ β V, w588642 M P β V → J.sup V.valuation = V.valuation (G β * w351761 M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, w588642 M P β V →
    (s - if β = β₀ ∨ S.w224517 β = β₀ then G β₀ else 0) / (G β * w351761 M P β ^ k β) ∈ V

def Lift : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, v249888 E M P io f lam →
  w111917 M P G k → ∃ Γ : Finset (w467740 F ρ), ∀ β V, w588642 M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * w351761 M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ v657442 V (G β * w351761 M P β ^ k β)
      (insert ((w351761 M P β ^ 2)⁻¹ • up F (v132842 P io (1 : Fin ρ → Ω) β)) (v602622 F (1 : Fin ρ → Ω)))

def w438786 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  v249888 E M P io f lam → w524132 E.X M n G → w111917 M P G k → w644832 b M P ω io la →
    ∃ d d', w052289 E.X M P τ lam G k io la d d'

def w529062 : Prop := w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  v249888 E M P io f lam → w062374 E b M (t - algebraMap L Ω c) lam → w997197 E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.w224517 β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.v129527 β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ w734887 E d ∧
      w687699 E.κ (lam β, 1) ∈ v657442 V (M.gen E.X β) (w734887 E d)

def w890210 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S →
      Finset S.w931005 → Ω → ℕ → ℕ → Finset (w702225 Ω F ρ) → Finset (w702225 Ω F ρ) → Prop) : Prop :=
  w305099 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', v249888 E M P io f lam →
    w524132 E.X M n G → w062374 E b M (t - algebraMap L Ω c) lam → 0 < N → v494048 b M P ω N k → w644832 b M P ω io la →
      w052289 E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def w611141 : Prop := w890210 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => w668408 E n d ∧ w813601 d d ∧ w813601 d d'

def w099486 : Prop := w890210 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, w165908 b V → w514595 t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ v142819 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def w112289 : Prop := w890210 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, w353121 E.X b M P ω ξ ≤ y → w711897 E b d (∑ β ∈ P, w553964 (b ω) ^ 2 / M.v725453 β) y

def w190229 : Prop := w890210 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, v028199 t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, w553964 (b ω) ^ 2 / M.v725453 β)

def v818345 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : w267866 L t) d d' y, w767388 L t (E.v157470 m) n N b.1 d d' y →
    w767388 L t E n N b.1 (d.image (w702225.v157470 m)) (d'.image (w702225.v157470 m)) y

def w184612 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S) P ω
  N G k y, w740853 E.X b.1 M P → 0 < N → w524132 E.X M N G → v494048 b.1 M P ω N k → w353121 E.X b.1 M P ω ξ ≤ y →
    ∃ d d', w767388 L t E (N * N) N b.1 d d' y

def w618230 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.v414455 L t j → ∀ (b b' : w267866 L t) n N d d' y,
  b.w492574 j.τ b' → w767388 L t E n N b'.1 d d' y → w767388 L t E n N b.1 (d.image (w702225.v481252 j)) (d'.image (w702225.v481252 j)) y

def v858877 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) n N d d' e e' y,
  w767388 L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ v441415 b.1 d i) → (∀ i ∈ e', w720548 b.1 d' i) →
    w767388 L t E n N b.1 e e' y

def w816080 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : w267866 L t) n N d d' y (c : Ω), c ≠ 0 →
  w767388 L t E n N b.1 d d' y → w767388 L t E n N b.1 (d.image (w702225.w942729 c)) (d'.image (w702225.w942729 c)) y

def w712604 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : w267866 L t) n N d d', 0 < N →
  w042895 L t E n N b₀.1 d d' → w181039 fun b : w267866 L t => w042895 L t E n N b.1 d d' ∧ v024315.w042895 L t E n b.1 d

def v992012 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : w267866 L t) n N d d' e e',
  w042895 L t E n N b₀.1 d d' → w042895 L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : w267866 L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', w720548 b.1 (d'.image (w702225.w942729 c)) (i.w942729 c')

def v419420 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : w267866 L t → ℝ) (ε : ℝ), v114827 φ →
  (∀ b, w290225 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : w267866 L t → ℝ) (n N : ℕ), 0 < N ∧ v114827 y ∧
    v463997 y ≤ v463997 φ + ε ∧ ∀ b, ∃ d d', w767388 L t E n N b.1 d d' (y b)

def w854257 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : w267866 L t → ℝ) n N, 0 < N → v114827 y →
  (∀ b, ∃ d d', w767388 L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, w767388 L t E n N b.1 d d' (y b)

def w710469 : Prop := w065363 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : w267866 L t → ℝ) (n : ℕ) d, v114827 z →
  w668408 E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ v028199 t E n b.1 d μ 𝒱 z') →
    w953472 L Ω (fun i : d => i.1.g.2) (w133511 L t E d (n + 1) z) ∧ w953472 L Ω (fun i : d => i.1.s) (w133511 L t E d n 0) ∧
      w953472 L Ω (fun q : E.l => q.1) (w133511 L t E d 3 0)

def v651840 : Prop := w510811 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : w267866 L t, w042895 L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : w267866 L t → (Fin s → Ω) → ℝ≥0), w092911 ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ v142819 b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → w258027 ν' κ' → w618655 L Ω (v516306 t K E d) ∧
      ∃ P G G' Ψ, v930451 A A' κ' ν' P G G' Ψ N (w930378 K d) (w809109 t K E) ((1 / N : ℚ) • v516306 t K E d)

def v352400 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), w179268 (v500975 s)) ∧ (∀ D D' : v445937 K, w179268 D → w179268 D' → w179268 (D + D')) ∧
  (∀ (q : ℚ) (D : v445937 K), 0 ≤ q → w179268 D → w179268 (q • D)) ∧ ∀ D : v445937 K, ∃ D', w179268 D' ∧ w179268 (D' - D)

def v035396 : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : v445937 K), w179268 (D - D₁) → w179268 (D - D₂) → ∃ G : Finset W, ∀ V u u₁ w188269, v893965 D V u → v893965 D₁ V u₁ →
    v893965 D₂ V w188269 → w502884 G V = v657442 V (u / u₁) G₁ ⊔ v657442 V (u / w188269) G₂

def v850939 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ A A', w053146 L t x A A' → ∀ (r : ℕ) κ
  (ν : w267866 L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D w859874 w418122 Q, v930451 A A' κ ν P G G' Ψ N D w859874 w418122 → w179268 Q →
    w179268 (D - w418122 + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), w681938 A A' κ ν P H D' w859874 w418122 ∧
      Sub L Ω H H' D' (D - w418122 + Q + (k : ℚ) • v892529 K t)

def w795699 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ B, w706670 L t x B → (∀ D, w179268 D → w081366 L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (w467740 K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    w916388 ε e → w175802 L Ω G e M → w081366 L Ω B (M (Fin.last r).castSucc - D + D')

def w545467 : Prop := w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 => ∀ B z G' D', w706670 L t x B →
  w306008 L t B (D' + w418122) w859874 w418122 z → w081366 L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ v791119 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B w859874 w859874 ≤ w180682 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (v892529 K t) w859874 + 3 * z

def w694640 : Prop := v119115 → w534390
def w251773 : Prop := v119115 → w769332
def w549503 : Prop := v119115 → w177257
def w676170 : Prop := v119115 → v405171
def w506178 : Prop := v119115 → Lift
def w961062 : Prop := v119115 → v405171 → Lift → w438786
def w979921 : Prop := v119115 → w529062
def w448927 : Prop := v119115 → w611141
def w923564 : Prop := v119115 → w529062 → w099486
def w184079 : Prop := v119115 → w112289
def w440152 : Prop := v119115 → w190229
def w700207 : Prop := v119115 → v818345
def w190637 : Prop := v119115 → w618230
def w177684 : Prop := v119115 → v858877
def w245073 : Prop := v119115 → w816080
def w659582 : Prop := v119115 → w712604
def w959243 : Prop := v119115 → v992012
def w692673 : Prop := v119115 → w534390 → w184612 → w618230 → v419420
def w248943 : Prop := v119115 → w618230 → v858877 → w816080 → w712604 → v992012 → w854257
def w880216 : Prop := v119115 → w710469
def w623913 : Prop := v119115 → v651840
def w468617 : Prop := v352400
def w557501 : Prop := v035396
def w145673 : Prop := v119115 → v352400 → v035396 → v850939
def w562774 : Prop := v119115 → w795699
def w934357 : Prop := v119115 → w324180 → w904736 → w795699 → w545467

end w439130.w893729.v024315.w386538
