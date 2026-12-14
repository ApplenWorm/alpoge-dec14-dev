import P.M93876

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def w187659 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.w931005), v954533 b V.v f → (∀ β ∈ B, V.w799124 f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.w993481 Ω f β β'

def w700125 : Prop := w361255 → w187659

def w615724 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), v954533 b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.w799124 f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def w262485 : Prop := w325526 → w787180 → w133420 → w742858 → w361255 → w233111 → w108652 → w615724

def w615998 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f →
  (∀ x : w877358 Ω F, x.v494659 0 f → b (x.val f) ≤ 1 → ∃ β, V.w056596 b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.w799124 f β ∧ ∀ a ∈ V.A Ω f, w (a - w220534 Ω (V.ev β a)) < 1

def w921503 : Prop := w325526 → w591194 → w361255 → w615724 → w615998

def v291673 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), v954533 b V.v f → v954533 b V.v (f - w220534 Ω l)⁻¹ ∧
  (∀ β, (V.w799124 (f - w220534 Ω l)⁻¹ β ↔ ¬(V.w799124 f β ∧ V.ev β f = l)) ∧
    (¬V.w799124 f β ↔ V.w799124 (f - w220534 Ω l)⁻¹ β ∧ V.ev β (f - w220534 Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.w993481 Ω f β β' → V.ev β f ≠ l → V.w993481 Ω (f - w220534 Ω l)⁻¹ β β'

def w020048 : Prop := w325526 → w591194 → w742858 → w361255 → v291673

def v981940 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, v954533 b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  v954533 b V.v (f ^ n + w220534 Ω ν * g) ∧ (∀ x : w877358 Ω F, x.v494659 0 (f ^ n + w220534 Ω ν * g) ↔ x.v494659 0 f) ∧
    ∀ β, V.w799124 (f ^ n + w220534 Ω ν * g) β ↔ V.w799124 f β

def w579405 : Prop := w325526 → w591194 → w742858 → w361255 → v981940

def w454657 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, v954533 b V.v f → V.w799124 f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.w056596 b f β x), x.v121985 a = ∑ᶠ (β') (_ : V.w993481 Ω f β β'), β'.2.v121985 (V.red β'.1 a)

def w756211 : Prop := w325526 → w742858 → w361255 → w233111 → w187659 → w615998 → v981940 → w454657

def w534390 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, v954533 b V.v f → V.w799124 f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.w056596 b f β x), x.v121985 a = ∑ᶠ (β') (_ : V.w993481 Ω f β β'), V.v276258 Ω β' a

def w694640 : Prop := w325526 → w787180 → w133420 → v090508 → w742858 → w361255 → w454657 → w534390

def w112275 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), v885827 b (w223440 V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def w000878 : Prop := w742858 → w112275

def w369786 : Prop :=
  ∀ (L : Type) [Field L] (S : w753444 L) (y : ∀ i, S.K i) (B : Finset S.w931005) (π : S.w931005 → S.w931005),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.v494659 0 (y β.1) ∧ (π β).2.v494659 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.w931005, β.2.v494659 (n * min 0 (β.2.v121985 (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, w236986 L (S.K i) : ℤ) = n * ∑ i, (v964276 L (y i)).w438562 + S.n

def w928272 : Prop := w325526 → w369786

def w881224 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.w931005) (π : S.w931005 → S.w931005), v954533 b V.v f →
  (∀ β ∈ B, V.w993481 Ω f β (π β) ∧ π β ∉ B) → ∑ i, w236986 L (S.K i) + B.card + 1 ≤ w236986 Ω F + S.n ∧
    (w236986 Ω F + S.n ≤ ∑ i, w236986 L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.w799124 f β → β.2.v494659 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def w398003 : Prop := w325526 → w591194 → w743118 → w742858 → w361255 → w194210 → w112275 → w369786 → w881224

def w161121 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.w984841 b f →
  2 * (w236986 Ω F + S.n) = 2 * ∑ i, w236986 L (S.K i) + S.v259673.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.w799124 f β → β.2.v494659 0 (q β.1)) →
    (∀ β ∈ S.v259673, β.2.val (q β.1) = (S.w224517 β).2.val (q (S.w224517 β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.w799124 f β → (V.w993481 Ω f β β' ↔ β' = β ∨ β' = S.w224517 β)

def w031680 : Prop := w325526 → w742858 → w361255 → w881224 → w161121

def w350314 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.w931005) (y : S.K β.1), V.w984841 b f → V.w799124 f β → β.2.v494659 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.w224517 β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.v259673 → V.red (S.w224517 β).1 a = β.2.val y • V.red (S.w224517 β).1 s)

def w251048 : Prop := w325526 → w742858 → w361255 → w161121 → w350314

def w524463 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.w984841 b f → V.w799124 f β → ∀ a ∈ V.Loc β (V.w056596 b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def w062755 : Prop := w325526 → w742858 → w361255 → w350314 → w524463

def w922884 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.w984841 b f → V.w799124 f β → V.Germ b β (V.w056596 b f β)

def w458646 : Prop := w325526 → w742858 → w361255 → w534390 → w161121 → w350314 → w524463 → w922884

def w430879 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (C : w877358 k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.v494659 0 u ∧ ∀ j, x.v494659 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.v121985 u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.v494659 0 ((∑ j, c j • r j) / u)

def w335094 : Prop := w325526 → w430879

def w254796 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.v259673, ∀ C, V.Germ b β C → V.Germ b (S.w224517 β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.v121985 (V.red β.1 a) = 1 → V.v (S.w224517 β).1 a < 1 →
  (S.w224517 β).2.v121985 (V.red (S.w224517 β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def w965126 : Prop := w325526 → w742858 → w430879 → w254796

def w018756 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.v259673, ∀ C t, V.Germ b β C → V.Germ b (S.w224517 β) C →
  V.w739545 β (S.w224517 β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.v121985 (V.red β.1 a) = 1 → s ≤ V.v (S.w224517 β).1 a

def w208830 : Prop := w325526 → w742858 → w018756

def w648461 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.v259673, ∀ C t, V.Germ b β C → V.Germ b (S.w224517 β) C →
  V.w739545 β (S.w224517 β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.v121985 (V.red β.1 x) = 1 ∧
    (S.w224517 β).2.v121985 (V.red (S.w224517 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def w388679 : Prop := w325526 → w742858 → w254796 → w018756 → w648461

def w470939 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.w984841 b f → ∃ l : L, V.w984841 b (f - w220534 Ω l)⁻¹

def w260885 : Prop := v291673 → w470939

def w665080 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.w984841 b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.w799124 f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.w056596 b f β), w a ≤ 1

def w285332 : Prop := w591194 → w361255 → w615998 → w524463 → w665080

def v748001 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.w984841 b f → ∃ sp : w877358 Ω F → S.w931005,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.w224517 β) ∧
  (∀ β ∈ S.v259673, ∀ x, sp x = β ∨ sp x = S.w224517 β ↔ V.w056596 b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.w224517 β, w a ≤ 1

def w727392 : Prop := w325526 → w361255 → w615998 → v291673 → w161121 → w922884 → w470939 → w665080 → v748001

def w043370 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.w984841 b f →
  (∀ β ∈ S.v259673, ∃ t, V.w739545 β (S.w224517 β) (V.w056596 b f β) t) → ∃ sp par, w887255 X b ⟨V, sp, par⟩

def w568818 : Prop := w325526 → w591194 → w132905 → w742858 → w854030 → w161121 → w648461 → v748001 → w043370

def w950185 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), w338792 L b →
  ∀ B : Finset Ω, ∃ p, w476805 b B p

def w597321 : Prop := w950185

def w682888 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), w476805 b B p → ∀ π₀ ∈ B.offDiag,
  w549286 b w (w739387 x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (v445051 x p π) ≤ 1) ∧ w549286 b w (∑ π ∈ B.offDiag, v445051 x p π)

def w240648 : Prop := w787180 → w591194 → w133420 → w682888

def w940898 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), w476805 b B p →
  (∀ c, x ≠ algebraMap Ω F c) → w549286 b w (∑ π ∈ B.offDiag, v445051 x p π) →
    ∃ π ∈ B.offDiag, w549286 b w (w739387 x π.1 π.2)

def w935518 : Prop := w591194 → w940898

def w014834 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : w877358 Ω F), w476805 b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.v494659 0 (∑ π ∈ B.offDiag, v445051 x p π) → ∀ π ∈ B.offDiag, y.v494659 0 (v445051 x p π)) ∧
    ((y.v494659 0 x → y.val x ∈ B) → y.v494659 0 (∑ π ∈ B.offDiag, v445051 x p π) ∧ b (y.val (∑ π ∈ B.offDiag, v445051 x p π)) ≤ 1)

def w223891 : Prop := w325526 → w014834

def w931858 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.w931005), w476805 b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = w739387 x π₀.1 π₀.2 → ¬β.2.v494659 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.w799124 (v445051 x p π) β

def w398027 : Prop := w325526 → w742858 → w931858

def w602141 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : w877358 Ω F, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : w753444 L) (V : w815563 F S) (f : F), w398337 b V ∧ V.v370472 b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, w549286 b w (w739387 X.x π.1 π.2)

def w987989 : Prop := w325526 → w591194 → w133420 → w583696 → w507421 → w742858 → w950185 →
  w682888 → w940898 → w014834 → w931858 → w602141

def v518328 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.v370472 b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.w993481 Ω f β β' → (V.w929671 β (w739387 X.x π.1 π.2)⁻¹ → V.w929671 β' (w739387 X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.w929671 β (w739387 X.x e (e + π.2 - π.1)) → V.w929671 β' (w739387 X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.w056596 b f β y → y.v494659 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.w929671 β (w739387 X.x e (e + π.2 - π.1))

def w276543 : Prop := w325526 → w742858 → w361255 → v518328

def v815919 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.v370472 b X B f → V.w799124 f β → ∃ a : Ω,
  (∀ β', V.w993481 Ω f β β' → V.v276258 Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.w056596 b f β y → y.v494659 0 X.x → y.val X.x ∈ B → y.val X.x = a

def w086355 : Prop := w325526 → w591194 → w742858 → w361255 → v518328 → v815919

def w387482 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F) (P : w877358 k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.v494659 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.v121985 (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.v121985 (u • X.x + algebraMap k F c) - 1

def w021194 : Prop := w325526 → w387482

def w989900 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.v370472 b X B f → V.w799124 f β →
  (∀ β', V.w993481 Ω f β β' → V.v276258 Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.w056596 b f β y → y.v494659 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.w993481 Ω f β β' → S.w091031 β' = V.v276258 Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.v105279 Ω f β =
      V.o097893 Ω f β - {y | V.w056596 b f β y ∧ y.v121985 (X.x - algebraMap Ω F a) ≠ 0}.ncard

def w998946 : Prop := w325526 → w742858 → w361255 → w534390 → w387482 → w989900

def w917284 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.v370472 b X B f → V.w799124 f β →
  V.up b X f β - V.v105279 Ω f β ≤ 2 * ((V.o097893 Ω f β : ℤ) - 1) ∧
    (2 * ((V.o097893 Ω f β : ℤ) - 1) ≤ V.up b X f β - V.v105279 Ω f β → V.w733139 b X f β)

def w275090 : Prop := w325526 → w742858 → w361255 → w534390 → v815919 → w387482 → w989900 → w917284

def v575130 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.v370472 b X B f → V.w799124 f β₀ →
  ∃ R : Finset S.w931005, β₀ ∈ R ∧ V.w355524 Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (w236986 Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.v105279 Ω f β ≤ ∑ i, (2 * (w236986 L (S.K i) : ℤ) - 2)

def w788832 : Prop := w325526 → w361255 → w615998 → w387482 → v575130

def w808666 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.w931005), v954533 b V.v f → V.w355524 Ω f R →
  ∑ i, (w236986 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.o097893 Ω f β : ℤ) - 1) + 1 ≤ w236986 Ω F + S.n

def w784669 : Prop := w361255 → w881224 → w808666

def w548081 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.v370472 b X B f → (∀ β, V.w799124 f β → V.w733139 b X f β) ∧
  ∃ R : Finset S.w931005, V.w355524 Ω f R ∧
    (w236986 Ω F + S.n : ℤ) ≤ ∑ i, (w236986 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.o097893 Ω f β : ℤ) - 1) + 1

def w738092 : Prop := w361255 → w917284 → v575130 → w808666 → w548081

def w559799 : Prop := w699121 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.v370472 b X B f →
  ∃ (S' : w753444 L) (V' : w815563 F S'), w398337 b V' ∧ V'.w984841 b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.v259673, ∃ a : Ω, V'.w739545 β (S'.w224517 β) (V'.w056596 b f β) (X.x - algebraMap Ω F a)

def w339762 : Prop := w361255 → w548081 → w559799

def w491059 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : w877358 Ω F, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, w549286 b w (w739387 X.x π.1 π.2)) ∧
    ∀ β ∈ S.v259673, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.w224517 β).1 (X.x - algebraMap Ω F a)

def w623812 : Prop := w043370 → w602141 → w559799 → w491059

def v102728 : Prop := w821214 fun L Ω F _ _ _ _ _ b =>
  ∀ [w030724 Ω F] (X : Frame Ω F) (S : w753444 L) (M : w289150 Ω F S), w887255 X b M → S.w591428

def w093803 : Prop := w325526 → w742858 → v102728

def w697494 : Prop := w357362 fun L Ω F _ _ _ _ _ t =>
  ∀ C : v861911 L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : w877358 Ω F, y.v494659 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def w237993 : Prop := w325526 → w387482 → w697494

def w761229 : Prop := w357362 fun L Ω F _ _ _ _ _ t =>
  ∀ (C : v861911 L F t) (b : w267866 L t) (B : Finset Ω) (S : w753444 L) (M : w289150 Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, w549286 b.1 w (w739387 C.X.x π.1 π.2)) → C.w746031 b M

def w656858 : Prop := w761229

def w488121 : Prop := w357362 fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  w181039 fun b : w267866 L t => ∀ π ∈ B.offDiag, ∀ w, w549286 b.1 w (w739387 x π.1 π.2) ↔ w549286 b.1 w x

def w118022 : Prop := w900823 → w591194 → w559294 → w488121

def w526010 : Prop := w357362 fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  w181039 fun b : w267866 L t => ∀ w, w549286 b.1 w x → w a ≤ 1

def w709672 : Prop := w325526 → w900823 → w787180 → w133420 → w559294 → w526010

def w529663 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ N N' : v752461 L t,
  w181039 fun b : w267866 L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.w492574 γ b → ∀ a ∈ N'.1, γ a = a

def w629154 : Prop := w900823 → w559294 → w529663

def w112027 : Prop := w357362 fun L Ω F _ _ _ _ _ t =>
  ∀ C : v861911 L F t, w181039 fun b : w267866 L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.w492574 γ b →
  ∀ f, (∀ w, w549286 b.1 w C.X.x → w f ≤ 1) → ∀ w, w549286 b.1 w C.X.x → w (C.ρ γ f - f) < 1

def w811580 : Prop := w325526 → w900823 → w787180 → w133420 → w583696 → w811214 → w559294 →
  w387482 → w526010 → w529663 → w112027

def w082139 : Prop := w357362 fun L Ω F _ _ _ _ _ t =>
  ∀ C : v861911 L F t, w181039 C.w767388 ∧
  w181039 fun b : w267866 L t => ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ ∀ i, w549286 b.1 (M.v i) C.X.x

def w786253 : Prop := w900823 → w559294 → w491059 → v102728 → w697494 → w488121 → w112027 →
  w082139

end w439130.w902588.w984841
