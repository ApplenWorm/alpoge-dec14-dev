import P.M60413

noncomputable section
namespace w439130.w559789
open Classical w439130.w469703 w439130.w057554 Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := v407895 D (u 1 / u 3)
def w563421 : F := v407895 D (u 0 / u 1) / lam D u
def w721339 : F := w403562 D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def v930430 (c : F) : F := w563421 D u + D (w563421 D u) / lam D u + c * w563421 D u ^ 2
def w281531 (c : F) : F := δ (w563421 D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (w563421 D u) / lam D u + c * w563421 D u * 2 * w721339 D δ u
def v778588 : F := v015178 D u (fun i => D (D (u i))) 0
def w859662 : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def w574720 : Γ := w (u 0 * u 1 * u 3 * v930430 D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def w822701 : Γ := w (u 0 * u 1 * w281531 D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / n746359 w u ^ 2
def w476996 : Γ := if w (u 2) = w (u 3) then w574720 D w (w859662 w u) else w574720 D w (w023256 (w859662 w u))
def w680947 : Γ := w822701 D w δ (w859662 w u)
def w580876 : Γ := max (w680947 D w δ u) (w680947 D w δ (w023256 u))
def w960669 (Θ : Γ) : Prop := w (u 3) = n746359 w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * w563421 D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * w721339 D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * w793085 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (w859662 w u)) = L ∧ w (u 0 + u 1) < n746359 w u ∧
  w960669 D w δ (w859662 w u) Θ ∧ w960669 D w δ (w023256 (w859662 w u)) Θ
def w257818 : Set F := v929462 u ∪ {g | (∃ i j, g = v407895 D (u i / u j)) ∨ g = v778588 D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def v013067 : Set F := w111896 100 (w083519 D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  w721339 D δ (u ∘ σ) :: w793085 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [v930430 D (u ∘ σ) c, w281531 D δ (u ∘ σ) c])
variable (K) in
def w956620 (r : ℤ) (v : Valuation F Γ) : Prop := w877358 K v ∧ (∃ t, w875373 (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : v895175 2 K F D)
def w582286 (L Θ : Γ) : Prop := L ≠ 0 ∧ w875373 L = 0 ∧ Θ ≠ 0 ∧ w875373 Θ = 0 ∧ Θ ≤ S.w579066 2 ∧ One D S.w579066 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def w526652 (Θ : Γ) : Prop := w476996 D S.w579066 u ≤ S.w579066 8 ^ 4 * Θ ^ 2 ∧ ∀ d, w476996 D (S.w d) u ≤ S.w579066 8 ^ 4 * Θ ^ 2
def w749538 (Θ : Γ) : Prop := S.w579066 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.w579066 S.δ0 u ∧ ∀ d, w580876 D (S.w d) (S.δ d) u ≤ w580876 D S.w579066 S.δ0 u
end

def w280684.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : w280684 D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : w280684 D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v w573381 hb => have ⟨x, d, a, b⟩ := C.marks v w573381 hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def w303228 : Prop := w775528 fun {K _} _ _ _ D u => v078632 D → w493529 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, w956620 K u 1 v → ∀ v', w877358 K v' → (∃ t, w875373 (v' t) = 1) → ∑ i, v121985 v' u i ∣ 8 ∨ ∀ i, v121985 v' u i = 0
def w763275 : Prop := w775528 fun {K _} _ _ _ D u => w493529 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ w956620 K u 7 v

def w142417 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    v895175 2 K F D → Γ → Prop) : Prop :=
  w775528 fun {K F} _ _ _ D u => ∀ (S : v895175 2 K F D) L Θ, w582286 u S L Θ → P u S Θ
def w393561 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → v895175 2 K F D) → Γ → Prop) : Prop :=
  w775528 fun {K _} _ _ _ D u => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, w257818 D u ⊆ B →
    ∀ (C : w280684 D B fun δ _ => v013067 D δ u) L Θ, (∀ x, w582286 u (C.S x) L Θ) → P u C.S Θ

def w200138 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => w020247 u C ∅ ∧ ∀ x d k,
  w733006 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * w492462 D ((C.S x).w d) ((C.S x).δ d) u
def w022176 : Prop := w608355 fun {_ _} _ _ _ {_} u {_} C => ∀ x d, v081207 ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, w582286 u (C.S y) L Θ
def w687860 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, w553964 (max (w476996 D (S.w d) u) (S.w579066 8 ^ 4 * Θ ^ 2)) = w553964 (max (w476996 D S.w579066 u) (S.w579066 8 ^ 4 * Θ ^ 2))) ∧
  (S.w579066 8 ^ 4 * Θ ^ 2 < w476996 D S.w579066 u → (∀ d, w476996 D (S.w d) u ≤ w476996 D S.w579066 u) → ∀ d, w476996 D (S.w d) u = w476996 D S.w579066 u)
def w731940 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → (w492574 u S → S.w579066 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.w579066 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ w875373 Y = 0 ∧ Y < max (w580876 D S.w579066 S.δ0 u) (S.w579066 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, w023256 u],
    w553964 (max (w680947 D (S.w d) (S.δ d) b) Y) = w553964 (max (w680947 D S.w579066 S.δ0 b) Y)
def w940889 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → ¬ w492574 u S → ∀ b ∈ [u, w023256 u],
  w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u → ∀ d, w680947 D (S.w d) (S.δ d) b = w580876 D S.w579066 S.δ0 u
def w574294 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → w492574 u S →
  ∃ b ∈ [u, w023256 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ w680947 D (S.w d) (S.δ d) b = w580876 D S.w579066 S.δ0 u
def w529416 : Prop := w142417 fun {K _} _ _ _ {D} u S _ => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  w910758 S q (v013067 D (S.δ d) u) d → 0 ≤ w875373 (w476996 D (S.w d) u) ∧ ∀ b ∈ [w859662 (S.w d) u, w023256 (w859662 (S.w d) u)],
    w875373 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ w875373 (w822701 D (S.w d) (S.δ d) b) ∧
    (8 ∣ w875373 (S.w d (b 0 / b 1)) → 0 ≤ w875373 (S.w d (b 0 / b 1 * w563421 D b ^ 8)) ∧
      0 ≤ w875373 (S.w d (b 0 / b 1 * w721339 D (S.δ d) b ^ 8))) ∧ (w875373 (S.w d (b 0 / b 1)) ≠ 0 →
    (w822701 D (S.w d) (S.δ d) b ≠ 0 → w875373 (w822701 D (S.w d) (S.δ d) b) = 0 → w875373 (S.w d (b 0 / b 1)) = 8 ∧
      w822701 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (w563421 D b * w721339 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      w476996 D (S.w d) u = S.w d (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (w476996 D (S.w d) u ≠ 0 → w875373 (w476996 D (S.w d) u) = 0 → w875373 (S.w d (b 0 / b 1)) = 8 ∧
      w476996 D (S.w d) u = S.w d (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def w078447 : Prop := w393561 fun {_ _} _ _ _ {D _} u S Θ => (∀ x, w526652 u (S x) Θ) ∨
  (v778588 D u ≠ 0 ∧ D (v778588 D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).w579066 2 ^ 7 < Θ)
def w336670 : Prop := w393561 fun u S Θ => ¬ ∀ x, w526652 u (S x) Θ
def v028199 : Prop := w775528 fun {K _} _ _ _ D u => v078632 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → v778588 D u ≠ 0 →
  D (v778588 D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, w877358 K v → (∃ t, w875373 (v t) = 1) →
    ∑ i, v121985 v u i ∣ 8 ∨ ∀ i, v121985 v u i = 0

def w196558 : Prop := w784141 → w159059 → w647518 → w418697 → w228040 → w286344 → w200138
def w182625 : Prop := w176095 → w200138 → w022176
def w650954 : Prop := w687860 → w529416 → w078447
def w892027 : Prop := w731940 → w940889 → w574294 → w529416 → w336670
def w895605 : Prop := w022176 → w078447 → w336670 → v028199 → w303228 ∧ w763275

end w439130.w559789
