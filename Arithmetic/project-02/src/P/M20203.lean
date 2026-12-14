import P.M57357
import P.M79455

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal Classical

structure w186652 : Prop where
  w482450 : w325526
  w246212 : w900823
  w290733 : w740959

namespace v349236

def w784971 : Prop := ∀ (L : Type) [Field L] (S : w753444 L),
  (∀ i, S.d i = 2 * w236986 L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.w426872 i P = if ⟨i, P⟩ ∈ S.v259673 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.v121985 (S.gen β) = (S.X β.1).K β.2 + S.w426872 β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.v259673, E β.1 β.2 = 0) → (q ∈ S.w380327 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.w426872 i + E i)) ∧ ∀ β ∈ S.v259673,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.w224517 β).2.val (q (S.w224517 β).1 * S.gen (S.w224517 β) ^ n))

def w456169 : Prop := w423212 fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, w549286 b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : w753444 L) (V : w815563 F S), w398337 b V → ∀ i, w549286 b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → w549286 b (V.v i) f

def w925509 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.w785338 X 1 (X.D f) i = (S.X i).D (M.red i f)

def w964388 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → v885827 b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def v462320 : Prop := w491454 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.w698470 b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.v259673 → M.v (S.w224517 β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.v259673 → ∀ x, M.Over x β → x.v121985 (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.w698470 b β ξ) ∧ ∀ x, M.Over x β → x.v121985 a = m (x.val (M.par β)) ∧
    x.v121985 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.v121985 a

def v313830 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.v121985 u = 0) →
  M.v β.1 u = 1 → β.2.v494659 1 (M.red β.1 u - 1) → M.One b β u

def v674092 : Prop := w491454 fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.v129527 β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.w224517 β) ^ (k + 1))) * u

def v230335 : Prop := w491454 fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.v129527 β,
  β.2.v494659 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := w491454 fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.w931005) y, β.2.v494659 0 y →
  ∃ a ∈ M.v129527 β, M.red β.1 a = y ∧ (β ∈ S.v259673 → M.red (S.w224517 β).1 a = algebraMap L _ (β.2.val y))

def v421866 : Prop := w491454 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.w698470 b β c →
  ∃ P : L → w877358 Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).v121985 a = 0 ∧ b ((P l).val a) = s

def w941028 : Prop := w491454 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.v121985 (M.gen X β) = X.K x) ∧
  M.w393737 X (-1) β.1 (M.gen X β) = 1 ∧ M.w393737 X (-1) (S.w224517 β).1 (M.gen X β) = 1 ∧
    β.2.v121985 (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β) = 0

def w075061 : Prop := w325526 → w784971
def w314735 : Prop := w325526 → w784971 → w784177
def w322220 : Prop := v257469
def w729607 : Prop := w186652 → w456169
def w789479 : Prop := w186652 → w456169 → w925509 ∧ v189202
def w791722 : Prop := w186652 → w456169 → w964388
def w617468 : Prop := w186652 → v209447
def w317058 : Prop := w186652 → v209447 → v462320
def w415993 : Prop := w186652 → w456169 → v209447 → v462320 → v313830
def w525680 : Prop := w186652 → w456169 → v209447 → v462320 → v313830 → w272108
def w720744 : Prop := w186652 → v257469 → w456169 → v209447 → w272108 → v674092
def w403711 : Prop := w186652 → v209447 → v674092 → v230335
def w506178 : Prop := w186652 → v209447 → v462320 → w272108 → Lift
def w881934 : Prop := w186652 → v209447 → v674092 → v230335 → v265048
def w868326 : Prop := w186652 → v209447 → v462320 → w272108 → w333016
def w315469 : Prop := w186652 → v209447 → w272108 → v421866
def w502453 : Prop := w186652 → v209447 → w272108 → v230335 → v421866 → w528582
def w096397 : Prop := w186652 → v209447 → v462320 → w272108 → w160041
def w947228 : Prop := w186652 → w784177 → v209447 → v462320 → w925509 → v189202 → w941028 ∧ w391063
def w351401 : Prop := w186652 → w784177 → w456169 → w941028 → w391063 → v622112
def w314874 : Prop := w186652 → w784177 → w456169 → w964388 → v230335 → Lift → v622112 → v730478
def w190637 : Prop := w325526 → w618230

end v349236

structure w454377 : Prop where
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
  w140320 : w391063
  w672110 : v349236.w456169
  w753029 : v349236.w925509
  clear : v349236.v462320
  unit : v349236.v313830
  w083519 : v349236.w941028

end w439130.w902588
