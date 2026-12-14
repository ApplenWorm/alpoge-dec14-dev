import P.M04239

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal Classical

def w423212 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
    v696127 L t → ∀ (X : Frame Ω F) (b : w267866 L t), p L Ω F X b.1

structure w753444.v463352 {L : Type} [Field L] (S S' : w753444 L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def w753444.v463352.w059037 {L : Type} [Field L] {S S' : w753444 L} (I : S.v463352 S') (β : S.w931005) : S'.w931005 :=
  ⟨I.π β.1, β.2.v412612 ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def w753444.val {L : Type} [Field L] (S : w753444 L) (i : S.ι) : ℕ := (S.v259673.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace w289150
variable {S : w753444 L} (M : w289150 Ω F S) (b : Valuation Ω ℝ≥0)

def w698470 (β : S.w931005) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.v259673 → M.v (S.w224517 β).1 (M.par β) < b ξ)

def One (β : S.w931005) (u : F) : Prop := (∀ x, M.Over x β → x.v121985 u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.w224517 β} : Set S.w931005), M.v β'.1 u = 1 ∧ β'.2.v494659 1 (M.red β'.1 u - 1)

def w655218 (β : S.w931005) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  w549286 b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.v129527 β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : w205338 Ω F' F) : w289150 Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.v412612 j)
  par β := j.σ.symm (M.par β)

end w289150

structure w690427 (b : Valuation Ω ℝ≥0) {S : w753444 L} (M : w289150 Ω F S) : Prop extends w398337 b M.tow815563 where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.w224517 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.v121985 a = β.2.v121985 (M.red β.1 (c • a)) +
      if β ∈ S.v259673 then (S.w224517 β).2.v121985 (M.red (S.w224517 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.v129527 β ∧ β.2.v121985 (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.v259673 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.w224517 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.v129527 β, w a ≤ 1

theorem w887255.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (h : w887255 X b M) :
    w690427 b M :=
  ⟨h.tow398337, h.slope, h.par, h.centre⟩

def w491454 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S → Prop) : Prop :=
  w423212 fun L Ω F _ _ _ _ _ _ X b => ∀ (S : w753444 L) (M : w289150 Ω F S), w690427 b M → p L Ω F X b S M

def w784177 : Prop := ∀ (L : Type) [Field L] (S : w753444 L),
  (∀ i, S.d i = 2 * w236986 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.w426872 i P = if ⟨i, P⟩ ∈ S.v259673 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.v121985 (S.gen β) = (S.X β.1).K β.2 + S.w426872 β.1 β.2) ∧
  (∀ β ∈ S.v259673, S.val (S.w224517 β).1 = 2 → S.w278090 β ∈ S.v259673 ∧ S.w278090 β ≠ β ∧ S.w278090 (S.w278090 β) = β ∧
    ∀ γ ∈ S.v259673, γ.1 = (S.w224517 β).1 ↔ γ = S.w224517 β ∨ γ = S.w224517 (S.w278090 β)) ∧
  (S.w252693 → ∀ β ∈ S.v259673, (β ∈ S.w076362 ↔ S.w224517 β ∉ S.w076362) ∧
    (β ∈ S.w076362 → S.val (S.w224517 β).1 = 2 ∧ S.w278090 β ∈ S.w076362)) ∧
  (∀ n E q, (∀ β ∈ S.v259673, E β.1 β.2 = 0) → (q ∈ S.w380327 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.w426872 i + E i)) ∧ ∀ β ∈ S.v259673,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.w224517 β).2.val (q (S.w224517 β).1 * S.gen (S.w224517 β) ^ n))) ∧
  ∀ (S' : w753444 L) (I : S.v463352 S'), Function.Bijective I.w059037 ∧ ((∀ β, I.w059037 (S.w224517 β) = S'.w224517 (I.w059037 β)) →
    (∀ β, I.w059037 β ∈ S'.v259673 ↔ β ∈ S.v259673) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      w236986 L (S'.K (I.π i)) = w236986 L (S.K i))

def v257469 : Prop := w423212 fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), w549286 b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def v189202 : Prop := w491454 fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    w549286 b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ w549286 b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def v209447 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.w698470 b β (x.val (M.par β)) ∧ x.v121985 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.w698470 b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.v259673 → 0 < M.v725453 β ∧ M.v725453 (S.w224517 β) = M.v725453 β)

def w272108 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.v259673 → k = 0) ∧ (∀ ξ ∈ m.support, M.w698470 b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.v121985 a = m (x.val (M.par β))

def v265048 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.v129527 β) ∧
  ∀ a ∈ M.v129527 β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.v129527 β, ∃ a'' ∈ M.v129527 β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.w224517 β) * a''

def w333016 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.v129527 β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.w224517 β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.w224517 β)) < 1)

def w528582 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.w698470 b β c →
  ∃ m, M.w655218 b β c m ∧ ∀ c' m', b c' = b c → M.w655218 b β c' m' → m' = m

def w160041 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, ∀ a, (∀ x, M.Over x β → x.v494659 0 a) →
  M.v β.1 a = 1 → w553964 (M.v (S.w224517 β).1 a) ≤ β.2.v121985 (M.red β.1 a) * M.v725453 β ∧
    ∀ c m, M.w698470 b β c → M.w655218 b β c m → w553964 (m a) ≤ β.2.v121985 (M.red β.1 a) * w553964 (b c)

def v622112 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * w236986 Ω F - 2

def v730478 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ X b _ M => w887255 X b M

def w618230 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [w030724 Ω F']
  (j : w205338 Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → w690427 (b.comap j.τ.toRingHom) (M.move j)

def v220638 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' →
  ∀ (j : w205338 Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.v463352 S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.w059037 (S.w224517 β) = S'.w224517 (I.w059037 β)) ∧
    (∀ x β, M'.Over (x.v412612 j) (I.w059037 β) ↔ M.Over x β) ∧ (∀ β, M'.v725453 (I.w059037 β) = M.v725453 β) ∧
    Function.Bijective I.w059037 ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.w059037 β).2.v121985 (M'.red (I.w059037 β).1 (j.σ f)) = β.2.v121985 (M.red β.1 f)

def w391063 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.v259673, M.gen X (S.w224517 β) = -M.gen X β ∧
  β.2.v494659 1 (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β - 1)

def w446596 : Prop := w381578 fun _ _ _ _ _ _ _ _ _ X b S M => S.w252693 → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.w380327 n 0,
  ∃ q ∈ X.R n 0, w460837 X n b q ≤ 1 ∧ M.w785338 X n q = y

def w568436 : Prop := w381578 fun L _ _ _ _ _ _ _ _ X b S M => S.w252693 → ∀ β ∈ S.w076362, 0 < M.v113546 β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.w393737 X n β.1 q = 1 →
    (∀ P : w877358 L (S.K β.1), ⟨β.1, P⟩ ∉ S.v259673 → P.v494659 (-(n * (S.X β.1).K P)) (M.w785338 X n q β.1)) ∧
    w553964 (M.w393737 X n (S.w278090 β).1 q) ≤ β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) * M.v113546 β ∧
    w553964 (w460837 X n b q) ≤ β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) * M.v113546 β

structure w792033 : Prop where
  skel : w784177
  gaussSum : v257469
  vertex : v189202
  coord : v209447
  factor : w272108
  split : v265048
  inside : w333016
  middle : w528582
  w034263 : w160041
  degree : v622112
  fill : v730478
  move : w618230
  action : v220638
  w140320 : w391063
  w069986 : w446596
  chains : w568436

end w439130.w902588
