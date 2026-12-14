import P.M20203

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal Classical

def w753444.w993481 {L : Type} [Field L] (S : w753444 L) (ε : L) (E : ∀ i, v211053 L (S.K i)) (γ : ∀ β : S.w931005, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ w169090 L (E i)) ∧ ∀ β ∈ S.v259673,
      β.2.val (q β.1 * γ β) = ε * (S.w224517 β).2.val (q (S.w224517 β).1 * γ (S.w224517 β))}

def w753444.w355524 {L : Type} [Field L] (S : w753444 L) (T : Set S.ι) : Prop := ∀ β ∈ S.v259673, β.1 ∈ T → (S.w224517 β).1 ∉ T

def w289150.w199037 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : w753444 L} (M : w289150 Ω F S)
    (s : S.ι → Ω) (G : S.w931005 → F) (β : S.w931005) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace w880667

def v535731 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (E : v211053 k F)
  (Z : Finset (w877358 k F)) (γ : w877358 k F → F) (c : w877358 k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.v121985 (γ P) = E P) →
    2 * (w236986 k F : ℤ) - 2 + Z.card < E.v957260 → ∃ q ∈ w169090 k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def w263313 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (ε : L) (E : ∀ i, v211053 L (S.K i))
  (γ : ∀ β : S.w931005, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.v259673, γ β ≠ 0 ∧ β.2.v121985 (γ β) = E β.1 β.2) →
    S.w355524 T → (∀ i ∈ T, 2 * (w236986 L (S.K i) : ℤ) - 2 < (E i).v957260) → (∀ i ∉ T, S.d i < (E i).v957260) →
      2 * (finrank L (Submodule.span L (S.w993481 ε E γ)) : ℤ) = ∑ i, (2 * (E i).v957260 - S.d i)

def v900284 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def w637327 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.w931005 → F)
  (E : ∀ i, v211053 L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.v259673, G (S.w224517 β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.v121985 (M.w199037 s G β) = E β.1 β.2) →
    ∃ D : v211053 Ω F, D.v957260 = ∑ i, (E i).v957260 ∧ (∀ β ∈ S.v259673, ∀ x, M.Over x β → D x = x.v121985 (G β)) ∧
      (∀ x, M.sp x ∉ S.v259673 → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ w169090 Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.w993481 1 E (M.w199037 s G)

def v001272 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.w931005 → F) (T : Set S.ι)
  (Z : Finset S.w931005) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.v259673, G (S.w224517 β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.w355524 T → (∀ i ∈ T, 2 * (w236986 L (S.K i) : ℤ) - 2 < ∑ β ∈ S.v259673 with β.1 = i, β.2.v121985 (M.w199037 s G β)) →
  (∀ β ∈ S.v259673, β.2.v494659 0 (y β.1 * M.w199037 s G β) ∧
    β.2.val (y β.1 * M.w199037 s G β) = (S.w224517 β).2.val (y (S.w224517 β).1 * M.w199037 s G (S.w224517 β))) →
  (∀ β ∉ S.v259673, β.1 ∈ T ∨ β ∈ Z → β.2.v494659 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.v259673, ∀ x, M.Over x β → x.v494659 0 (a * G β)) ∧
      ∀ β ∉ S.v259673, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.v494659 0 a

def w558237 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, w549286 b w z → w (q / X.D z ^ n) ≤ w460837 X n b q) ∧ w460837 X n b q = Finset.univ.sup fun i => M.w393737 X n i q

def w845334 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : v211053 Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.v259673) → ∀ q ∈ X.R n E, (∀ i, M.w393737 X n i q ≤ 1) → M.w785338 X n q ∈ S.w380327 n (M.push E)

def w890181 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.w393737 X n β.1 q ∧ M.v (S.w224517 β).1 (q * M.gen X β ^ n) = M.w393737 X n (S.w224517 β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.v121985 (q * M.gen X β ^ n) = x.v121985 q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.v121985 u = 0 ∧ (β ∈ S.v259673 → β.2.val u = 1) ∧
    (M.w393737 X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.w785338 X n q β.1 * S.gen β ^ n * u)

def w456211 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (X : Frame Ω F)
  (j : w205338 Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, w460837 X n b' q = w460837 X n b (j.σ q)

def v633830 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def w208598 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def w203220 : Prop := w460624 fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  w181039 fun b : w267866 L t => ∀ w, w549286 b.1 w C.X.x → w f = 1

def w218277 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → w181039 fun b => w430315 b.1 (C.ν n b) e

def w634668 : Prop := w460624 fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), v885827 b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def v100803 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → w430315 b (v386819 b A) e

def w197807 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    w430315 b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def w369640 : Prop := w460624 fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.w492574 γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def w196453 : Prop := w325526 → v535731
def w305950 : Prop := w325526 → w784177 → v535731 → w263313
def w375869 : Prop := w325526 → w784177 → w263313 → w527604
def w234341 : Prop := w186652 → w454377 → v900284
def w707204 : Prop := w186652 → w454377 → w637327
def w187602 : Prop := w186652 → w454377 → w263313 → v900284 → w637327 → v001272
def w461619 : Prop := w186652 → w454377 → w890181
def w883143 : Prop := w186652 → w454377 → w890181 → w558237
def w535920 : Prop := w186652 → w454377 → w890181 → w845334
def w785061 : Prop := w186652 → w454377 → v900284 → w558237 → w845334 → w527604 → w738162 ∧ w446596
def w109150 : Prop := w186652 → w454377 → w890181 → w558237 → w568436
def w041364 : Prop := w325526 → w456211
def w631774 : Prop := w900823 → v633830
def w888355 : Prop := w325526 → w208598
def w180719 : Prop := w186652 → v257469 → w203220
def w066810 : Prop := w186652 → w454377 → w290191 → w558237 → w208598 → w203220 → w218277
def w031468 : Prop := w186652 → w454377 → w290191 → w558237 → w634668
def w254611 : Prop := v100803
def w937280 : Prop := w186652 → w456211 → v633830 → w634668 → v100803 → w197807
def w022149 : Prop := w186652 → w456211 → w634668 → w197807 → w369640
def w294174 : Prop := w186652 → w456211 → v633830 → w218277 → w634668 → v100803 → w197807 → w369640 → w277282

end w880667

structure w527779 : Prop where
  w382262 : w738162
  w268282 : w527604
  w069986 : w446596
  chains : w568436
  eval : w880667.v535731
  w667579 : w880667.w263313
  reduce : w880667.v900284
  twist : w880667.v001272
  w702814 : w880667.w890181
  w460837 : w880667.w558237
  w221004 : w880667.w456211

end w439130.w902588
