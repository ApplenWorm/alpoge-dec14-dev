import P.M57097
import P.M20165

noncomputable section
namespace w439130.w376741
open Classical w439130.w469703

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure w897359 (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  w727026 : ∀ i j, i ≠ j → v132842 D a i j ≠ 0

def w002935 (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def v992182 (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then w023256 a else a
def w021641 (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], w023256 a, ![a 3, a 2, a 1, a 0]] k
def v641011 (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := v132842 D a 3 1 / (a 1 * a 3)
def w129178 (a : Fin 4 → F) : F := lam D a ^ 2 * v641011 a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def m768693 (k : Fin 4) : F := 4 * v015178 D a (δ ∘ a) k
def w163276 : F := v641011 a * lam D a * symbol D δ (v641011 a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def w104755 : F := (m768693 D δ a 0 ^ 2 + a 1 * a 2 * v132842 D a 1 3 * v132842 D a 2 3) / a 0 ^ 7
def w409785 : F := (a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
  v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1 + v641011 a * a 0 * v132842 D a 1 3)) / a 2 ^ 14

def e721402 : Γ := max (w (a 0)) (w (a 1)) / n746359 w a
def o097893 : Γ := w (v641011 a) / n746359 w a ^ 8
def w153357 : Γ := w (v132842 D a 0 1) / n746359 w a ^ 2
def w544947 (k : Fin 4) : Γ := w (m768693 D δ a k) / n746359 w a ^ 3
def w874362 : Γ := Finset.univ.sup (w544947 D w δ a)
def w022940 : Prop := if e721402 w a < 1 then w153357 D w a < e721402 w a * f670928 D w a ∧ w544947 D w δ a 2 < e721402 w a * f670928 D w a
  else e721402 w (w023256 a) = 1 ∧ o097893 w a < 1 ∧ o153732 D w a < f670928 D w a ∧ w874362 D w δ a < f670928 D w a
def p531163 : Γ := f670928 D w a ^ 4 * o097893 w a ^ 2 / (e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8))
def w211410 : Γ := max (max ((o153732 D w a * f670928 D w a) ^ 2) (p531163 D w a))
  (if o097893 w a < e721402 w a ^ 8 then w (w163276 D δ a) ^ 2 else 0)
def w743370 : Γ := n746359 w a * if w (a 0) = n746359 w a then w (w104755 D δ a)
  else if w (a 2) = n746359 w a then w (w409785 D δ a) else w (w409785 D δ ![a 0, a 2, a 1, a 3])
def w130820 : Γ := Finset.univ.sup fun k => w743370 D w δ (w021641 k a)
def w359541 : Γ := if w211410 D w δ a ≤ (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2 then o153732 D w a * f670928 D w a
  else w130820 D w δ a
def v688224 : Γ := f670928 D w a / v081207 w a
def w623087 : Prop := o097893 w a < w 4 * v081207 w a ^ 8
def v238800 (X : Γ) : Prop := ∃ s, w022940 D w δ (v992182 s a) ∧ w211410 D w δ (v992182 s a) = X ^ 2 ∧
  w359541 D w δ (v992182 s a) ≤ w 2 * X
def v359527 (X : Γ) : Prop := v238800 D w δ a X ∧ (o097893 w a = v081207 w a ^ 8 ∨ w (w163276 D δ a) = X)

variable (ζ : F)
def v157470 (q : Fin 3 × Bool) : Fin 4 → F := v992182 q.2 (w002935 ζ q.1 a)
def w486531 : Γ := if h : ∃ q, w022940 D w δ (v157470 a ζ q) then w211410 D w δ (v157470 a ζ h.choose)
  else if h : ∃ q, e721402 w (v157470 a ζ q) < 1 then
    max (w153357 D w (v157470 a ζ h.choose) * f670928 D w a) (w544947 D w δ (v157470 a ζ h.choose) 2 ^ 2) ^ 2
  else max (f670928 D w a) (w874362 D w δ a) ^ 4
def v676901 : Γ := if h : ∃ q, w022940 D w δ (v157470 a ζ q) then w359541 D w δ (v157470 a ζ h.choose)
  else if h : ∃ q, e721402 w (v157470 a ζ q) < 1 then w130820 D w δ (v157470 a ζ h.choose) else w130820 D w δ a
def v426013 (X : Γ) : Prop := (¬ ∃ q, w022940 D w δ (v157470 a ζ q)) ∧ w486531 D w δ a ζ = X ^ 2 ∧ v676901 D w δ a ζ ≤ w 2 * X

def v929462 : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = v132842 D a i j}
def w083519 : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (v132842 D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := w021641 k (w002935 ζ i a)
    [v641011 b, w163276 D δ b, w104755 D δ b, w409785 D δ b, w409785 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (m768693 D δ b)
def w982453 : Set F := w111896 200 (w083519 D δ a ζ)

end w439130.w376741
