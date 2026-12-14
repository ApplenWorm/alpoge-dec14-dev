import P.M67850

noncomputable section
namespace w439130.w469703
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure w897359 (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  w727026 : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def v132842 (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def v015178 (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def w346881 (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def w580528 (δ : F → F) (a : Fin 4 → F) : F :=
  w346881 a * symbol D δ (w346881 a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def w198312 (a : Fin 4 → F) : F := v132842 D a 2 3 ^ 5 * (v132842 D a 1 2 ^ 7 + v132842 D a 1 3 ^ 7) / a 1 ^ 24
def w694462 (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def w023256 (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def n746359 : Γ := Finset.univ.sup fun i => w (a i)
def f670928 : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) / n746359 w a ^ 2
def o153732 : Γ := max (w (v132842 D a 0 1)) (w (v132842 D a 2 3)) / n746359 w a ^ 2
def v081207 : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / n746359 w a
def w426023 : Γ := (Finset.univ.sup fun k => w (v015178 D a (δ ∘ a) k)) / n746359 w a ^ 3
def w541482 : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (w580528 D δ a) * n746359 w a ^ 3
  else w (v015178 D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < n746359 w a then 2 else 0)) / n746359 w a ^ 3
def w450672 : Γ := max (max ((f670928 D w a * o153732 D w a) ^ 12)
    ((w (w346881 a) / n746359 w a ^ 7 * f670928 D w a ^ 2) ^ 12 / v081207 w a ^ 59))
  (max (v081207 w a ^ 11 * f670928 D w a ^ 10 * w541482 D w δ a ^ 14) (v081207 w a * w541482 D w δ a ^ 24))
def w492462 : Γ :=
  if h : ∃ i, o153732 D w (w694462 i a) < f670928 D w a then w450672 D w δ (w694462 h.choose a)
  else max (f670928 D w a) (w426023 D w δ a) ^ 24
def w460362 : Γ := ((∏ i, o153732 D w (w694462 i a)) / f670928 D w a) ^ 12

def v929462 : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = v132842 D a i j}
def w083519 : List F := List.ofFn a ++ List.ofFn (v015178 D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (v132842 D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [w346881 (w694462 i a), w580528 D δ (w694462 i a), w198312 D (w694462 i a), w198312 D (w023256 (w694462 i a))]
def w982453 : Set F := w111896 400 (w083519 D δ a)

def w596973 {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := w596973 (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  v015178 D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def v152324 {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def v492185 : Prop := ∀ k, w (a k) = n746359 w a → ∀ i j,
  w ((v152324 (sig D δ a k)).adjugate i j) < (f670928 D w a * n746359 w a) ^ 2

end w439130.w469703
