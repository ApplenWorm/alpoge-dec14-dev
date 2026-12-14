import P.M57097

noncomputable section
namespace w439130.w559789
open Classical w439130.w469703

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def w476491 (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure w702175 : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def v407895 (g : F) : F := D g / g
def w403562 (g h : F) : F := symbol D δ g h / 2
def v489398 (g h : F) : F :=
  w403562 D δ g h ^ 2 + q g / g ^ 2 * v407895 D h ^ 2 + q h / h ^ 2 * v407895 D g ^ 2 + v407895 D g * v407895 D h
def size (g h : F) : Γ := max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h)))
def v674267 : F := v489398 D δ q (-u 1 / u 3) (-u 2 / u 3)
def w057948 : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * v489398 D δ q U b + b * v407895 D U * (v407895 D b - v407895 D U)) / (1 + b) ^ 2
def w868153 : F := v407895 D (u 0 / u 1) + v407895 D (u 2 / u 3)

structure w897359 : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  w727026 : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * v407895 D (u i / u j) ^ 7) / n746359 w u ^ 2
def f670928 : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def o153732 : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def w648164 : Γ := w ((∏ i, u i) * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4
def w793085 : F := (u 0 + u 1) * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def w623087 : Prop := o153732 D w u < f670928 D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def w541482 : Γ := if w623087 D w u then w ((∏ i, u i) * w793085 D δ u ^ 7) * n746359 w u ^ 3
  else if w (u 0) = n746359 w u then w648164 D w δ u else w648164 D w δ (w023256 u)
def w450672 : Γ := max (max ((f670928 D w u * o153732 D w u) ^ 7)
    (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7))
  (max ((v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8) (w541482 D w δ u ^ 14))
def w381277 : Prop := ∃ i, o153732 D w (w694462 i u) < f670928 D w u
def w492462 : Γ := if h : w381277 D w u then w450672 D w δ (w694462 h.choose u)
  else max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def w293445 (E : F) : Prop := (w623087 D w u ∧ E = w057948 D δ q u / u 0) ∨ ((∀ i, ¬ w623087 D w (w694462 i u)) ∧
  ((w (u 0) = n746359 w u ∧ E = v674267 D δ q u / u 0) ∨ (w (u 0) < n746359 w u ∧ w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u ∧
    E = u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2)))
def v885041 (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def w135607 : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, w293445 D w δ q (u ∘ σ) E → v885041 w (u ∘ σ) E < w492462 D w δ u
def w831674 : Prop := ∀ i j, w (u i + u j) < n746359 w u

def v929462 : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def w083519 : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => v407895 D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => w403562 D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => w793085 D δ (w694462 i u)
def w982453 : Set F := w111896 400 (w083519 D δ u)

def w733006 (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ w293445 D w δ q (u ∘ c.1) c.2
  then v885041 w (u ∘ h.choose.1) h.choose.2 else 0
def v139093 : List F := [w057948 D δ q u, v674267 D δ q u,
  u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2,
  u 0 * v407895 D (u 0 / u 3) ^ 7 - u 1 * v407895 D (u 1 / u 3) ^ 7]
def w606219 : Set F := w111896 400 (w083519 D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ))
def v121985 (i : Fin 4) : ℤ := w875373 (w (u i)) - w875373 (n746359 w u)

end w439130.w559789
