import P.M14928

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

def w187659 : Prop := w491454 fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.w931005) (Z : Finset S.w931005), γ ≠ β →
  γ ≠ S.w224517 β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.v259673 ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.v129527 δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def w538943 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.v463352 S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.w931005 ≃ S'.w931005, ⇑e = I.w059037 ∧ M.v818778 M' e

def w400208 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' →
  ∀ e, M.v818778 M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def v722125 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' →
  ∀ e, M.v818778 M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.w224517 β) = S'.w224517 (e β) ∧ M'.v725453 (e β) = M.v725453 β

def v084879 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → w877358 L K, w744949 T pt

def w420249 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.w698470 b β c → M.w655218 b β c m →
  (∀ a ∈ M.v129527 β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.w698470 b γ c' → M.w655218 b γ c' m → γ = β ∨ γ = S.w224517 β) ∧
  (β ∈ S.v259673 → w553964 (m (M.par (S.w224517 β))) = M.v725453 β - w553964 (b c))

def w939193 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, ∀ c, M.w698470 b β c →
  ∃ C : v468098 L Ω F, v916798 b M β c C

def w305206 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, ∀ c (C : v468098 L Ω F),
  v916798 b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.w224517 β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.v121985 a = (C.pt l).v121985 (C.red (e • a)) +
      (if l = none then β.2.v121985 (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.w224517 β).2.v121985 (M.red (S.w224517 β).1 (e₂ • a)) else 0

def w097759 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, ∀ c (C : v468098 L Ω F),
  v916798 b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.v129527 β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.v494659 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.w224517 β).1 a ≤ 1) → w a ≤ 1

def w280229 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, ∀ c m, M.w698470 b β c → M.w655218 b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.v129527 β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.v494659 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def w349225 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : w753444 L)
  (E : Finset S.w931005) (C : E → v468098 L Ω F), S.w469873 E → Nonempty (S.w293591 C)

def w803877 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : w753444 L)
  (E : Finset S.w931005) (C : E → v468098 L Ω F), S.w469873 E → ∀ (I : S.w293591 C) (M : w289150 Ω F S), ∃ sp p, w465801 M I sp p

def w840036 (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : w753444 L), w289150 Ω F S → Prop) : Prop :=
  w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.w931005) (c : S.w931005 → Ω) (C : E → v468098 L Ω F) (I : S.w293591 C) sp p,
    S.w469873 E → (∀ e : E, v916798 b M e.1 (c e.1) (C e)) → w465801 M I sp p → r L Ω F b I.v801653 (M.v955376 I sp p)

def w691219 : Prop := w840036 fun _ _ _ _ _ _ _ _ b _ M => w398337 b M.tow815563 ∧ M.w615998 b
def w150220 : Prop := w840036 fun _ _ _ _ _ _ _ _ _ _ M => M.v494048
def w485099 : Prop := w840036 fun _ _ _ _ _ _ _ _ b _ M => M.w478944 b

def v407974 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.w931005) (c : S.w931005 → Ω), S.w469873 E →
  (∀ β ∈ E, M.w698470 b β (c β)) → ∃ (S' : w753444 L) (M' : w289150 Ω F S') (e : M.v200799 M') (new : S.w931005 → S'.ι),
    w690427 b M' ∧ w454006 e E new ∧ ∀ β ∈ E, M.w655218 b β (c β) (M'.v (new β))

def w495297 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : w753444 L)
  (M : w289150 Ω F S) (M' : w289150 Ω F S') (e : M.v200799 M') E new, S.w469873 E → w454006 e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.v259673, γ.1 = new β ↔ γ = S'.w224517 (e.up β) ∨ γ = S'.w224517 (e.up (S.w224517 β))

def w273102 : Prop := w491454 fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.v259673, S.val (S.w224517 β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.w278090 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.v895175 (S.w224517 β).1 x), x.v121985 a = β.2.v121985 (M.red β.1 (c • a)) +
      if S.w278090 β ≠ β then (S.w278090 β).2.v121985 (M.red (S.w278090 β).1 (c' • a)) else 0

def w817342 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.v259673, S.val (S.w224517 β).1 ≤ 2 → ∀ a,
  (∀ x, M.v895175 (S.w224517 β).1 x → x.v494659 0 a) → M.v β.1 a ≤ 1 → M.v (S.w278090 β).1 a ≤ 1 →
    ∀ γ : S.w931005, γ.1 = (S.w224517 β).1 → a ∈ M.v129527 γ

def w424316 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673,
  (w236986 L (S.K (S.w224517 β).1) = 0 → ∃ p, M.w678714 β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.w224517 β).1 G = b s'

def w129056 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, S.val (S.w224517 β).1 = 2 →
  (S.w278090 β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.w931005 → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    w553964 (b (s (S.w278090 β).1)) = -M.v113546 β ∧ (∀ γ ∈ S.v259673, G (S.w224517 γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.v121985 (G β) = 0) ∧ (M.Over x (S.w278090 β) → x.v121985 (G (S.w278090 β)) = 0)) ∧
    β.2.v121985 (M.w199037 s G β) = -1 ∧ (S.w224517 β).2.v121985 (M.w199037 s G (S.w224517 β)) = 1 ∧
    (S.w224517 (S.w278090 β)).2.v121985 (M.w199037 s G (S.w224517 (S.w278090 β))) = -1 ∧ (S.w278090 β).2.v121985 (M.w199037 s G (S.w278090 β)) = 1

def w622145 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673, S.val (S.w224517 β).1 = 2 →
  w236986 L (S.K (S.w224517 β).1) = 0 → (S.w278090 β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.w678714 β p ∧ M.w678714 (S.w278090 β) p' ∧
    c ≠ 0 ∧ w553964 (b c) = M.v113546 β ∧ p * p' = algebraMap Ω F c

def w294115 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.w637681 T → ∃ p : S.w931005 → F,
  ∀ β ∈ S.v259673, (S.w224517 β).1 ∈ T → M.w678714 β (p β) ∧ (S.w278090 β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ w553964 (b c) = M.v113546 β ∧
    p β * p (S.w278090 β) = algebraMap Ω F c)

def w867760 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : w753444 L) (T : Set S.ι),
  S.w637681 T → ∃ D : S.w637976 T, (∀ i ∈ T, ∃ β, (S.w224517 (S.w341588 T β)).1 = i) ∧ ∀ M : w289150 Ω F S, ∃ sp, ∀ p β x,
    (M.v809484 D sp p).Over x β ↔
      if (S.w224517 (S.w341588 T β)).1 ∈ T then M.v895175 (S.w224517 (S.w341588 T β)).1 x else M.Over x (S.w341588 T β)

def w082063 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.w637976 T) sp p, S.w637681 T →
  (∀ i ∈ T, ∃ β, (S.w224517 (S.w341588 T β)).1 = i) → (∀ β x, (M.v809484 D sp p).Over x β ↔
    if (S.w224517 (S.w341588 T β)).1 ∈ T then M.v895175 (S.w224517 (S.w341588 T β)).1 x else M.Over x (S.w341588 T β)) →
      (M.v809484 D sp p).v494048 ∧ (M.v809484 D sp p).w615998 b

def v717220 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.w637681 T →
  ∃ (S' : w753444 L) (M' : w289150 Ω F S') (e : M'.v200799 M), w690427 b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.w224517 β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.v259673, M'.v725453 β = if (S.w224517 (e.up β)).1 ∈ T then M.v113546 (e.up β) else M.v725453 (e.up β)

def w960669 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.v259673,
  (∃ c, c ≠ 0 ∧ 2 * w553964 (b c) = M.v725453 β) ∧ (∀ c, c ≠ 0 → 2 * w553964 (b c) = M.v725453 β → M.w698470 b β c) ∧
  (∀ m m', M.w628215 b β m → M.w628215 b β m' → m = m') ∧ ∀ m, M.w628215 b β m → M.w628215 b (S.w224517 β) m

def v735472 : Prop := w491454 fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, w668408 L b j → M.v601406 j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.w931005), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.w224517 β) = S.w224517 (ρ β) ∧
      (β ∈ S.v259673 → ∀ m m', M.w628215 b β m → M.w628215 b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def w847925 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.w931005) (S' : w753444 L) (M' : w289150 Ω F S') (e : M.v200799 M') (new : S.w931005 → S'.ι), S.w469873 E ∧
    (∀ β ∈ S.v259673, β ∈ E ∨ S.w224517 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.w224517 β).1)) ∧ w690427 b M' ∧ w454006 e E new ∧
      ∀ j, w668408 L b j → M.v601406 j → M'.v601406 j

def v028199 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (E : Finset S.w931005), S.w591428 → S.v562112 → 0 < ∑ i, S.d i →
  S.w469873 E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.w224517 β).1 = 0) →
    E.card < {i | ∃ β : S.w931005, β.1 = i ∧ (β ∈ E ∨ S.w224517 β ∈ E)}.ncard

def v728938 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : w753444 L)
  (M : w289150 Ω F S) (M' : w289150 Ω F S') (e : M.v200799 M') E new, S.w469873 E → w454006 e E new → S.v562112 →
    (∀ β ∈ S.v259673, β ∈ E ∨ S.w224517 β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.w224517 β).1 = 0) →
      S'.w637681 (e.ι '' {i | ∃ β : S.w931005, β.1 = i ∧ (β ∈ E ∨ S.w224517 β ∈ E)})

def w694506 : Prop := w381578 fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.v562112 →
  ∃ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' ∧ S'.n < S.n ∧ ∀ j, w668408 L b j → M.v601406 j → M'.v601406 j

def w664768 : Prop := w381578 fun L Ω F _ _ _ _ _ _ _ b S M => S.v562112 →
  (∃ β ∈ S.v259673, S.d β.1 = 0 ∧ S.d (S.w224517 β).1 = 0) →
  ∃ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' ∧ S'.n < S.n ∧ ∀ j, w668408 L b j → M.v601406 j → M'.v601406 j

def w750724 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => S.w252693 → ∀ β ∈ S.w076362, ∀ η > 0,
  ∃ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b M' ∧ ∃ β' ∈ S'.v259673, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.v121985 (M'.red β'.1 a) = β.2.v121985 (M.red β.1 a)) ∧ M.v113546 β - η ≤ M'.v725453 β' ∧ M'.v725453 β' ≤ M.v113546 β

def w700125 : Prop := w186652 → w454377 → w527779 → w187659
def w174274 : Prop := w186652 → w454377 → w538943
def w955533 : Prop := w186652 → w454377 → w527779 → w400208
def w008567 : Prop := w186652 → w454377 → w187659 → w400208 → v722125
def w801575 : Prop := w186652 → w454377 → w538943 → v722125 → v220638
def w445758 : Prop := w325526 → v084879
def w752355 : Prop := w186652 → w454377 → w187659 → w420249
def w756185 : Prop := w186652 → w454377 → v084879 → w420249 → w939193
def w563231 : Prop := w186652 → w454377 → w420249 → w305206
def w467283 : Prop := w186652 → w454377 → w280229
def w298791 : Prop := w186652 → w454377 → w280229 → w097759
def w477941 : Prop := w349225
def w203209 : Prop := w803877
def w804246 : Prop := w186652 → w454377 → w420249 → w097759 → w691219
def w928966 : Prop := w186652 → w454377 → w305206 → w150220
def w109521 : Prop := w186652 → w454377 → w485099
def w632749 : Prop := w939193 → w349225 → w803877 → w691219 → w150220 → w485099 → v407974
def w664722 : Prop := w784177 → w495297
def w146149 : Prop := w186652 → w454377 → w273102
def w650367 : Prop := w186652 → w454377 → w817342
def w231053 : Prop := w186652 → w454377 → w527779 → w424316
def w153013 : Prop := w186652 → w454377 → w424316 → w129056
def w840326 : Prop := w186652 → w454377 → w527779 → w273102 → w129056 → w622145
def w783778 : Prop := w186652 → w454377 → w424316 → w622145 → w294115
def w112268 : Prop := w784177 → w867760
def w915651 : Prop := w186652 → w454377 → w273102 → w817342 → w082063
def w950603 : Prop := w186652 → w454377 → w294115 → w867760 → w082063 → v717220
def w341219 : Prop := w186652 → w454377 → w960669
def w588697 : Prop := w186652 → w454377 → v220638 → w420249 → w960669 → v735472
def w176460 : Prop := v407974 → w960669 → v735472 → w847925
def w625959 : Prop := w784177 → v028199
def w132836 : Prop := w784177 → v728938
def w789804 : Prop := w454377 → v381901 → v717220 → v735472 → w694506
def w428720 : Prop := w454377 → v381901 → w495297 → v717220 → v735472 → w847925 → v028199 → v728938 → w664768
def w881213 : Prop := w454377 → w290191 → w495297 → w847925 → w694506 → w664768 → w014104
def w864693 : Prop := w186652 → w454377 → w420249 → v407974 → w495297 → v717220 → w750724
def w219141 : Prop := w186652 → w454377 → w527779 → w750724 → w566830

end w439130.w902588.w281130
