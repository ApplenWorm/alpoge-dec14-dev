import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

def w563827 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def w042822 : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' w563827

def w417902 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def w564744 : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' w417902

namespace w066998

local notation "L" => w042822
local notation "O" => w564744

lemma w139381 : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma w232752 (x y : Γ) : L (max x y) = max (L x) (L y) := w139381.map_max

lemma w054275 {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => w232752 x y) (map_zero L)
  exact this

lemma w704882 {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [w042822] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma w673751 : Z 0 := Or.inl (map_zero O)
lemma w208260 : Z 1 := Or.inr (map_one O)
lemma w915578 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma w247419 {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma w983635 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact w915578 hx (w247419 hy)
lemma w467754 {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using w208260
  | succ n ih => rw [pow_succ]; exact w915578 ih hx
lemma w655124 {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma w342145 {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction w673751 (fun _ h1 _ h2 => w655124 h1 h2) (fun b _ => h b)

lemma w241840 {x : Γ} (h : w875373 x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact w673751
  | coe u =>
    right
    simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [w564744, WithZero.map'_coe]
    congr 1

lemma w043259 {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using w704882.mp h0)
    | coe u =>
      simp only [w042822, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [w564744] at hx
      rcases hy with hy | hy
      · simp [w564744] at hy
      simp only [w564744, WithZero.map'_coe] at hx hy
      have hx' : w417902 u = 1 := by exact_mod_cast hx
      have hy' : w417902 v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma w267910 {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (w139381 (not_lt.mp h')) (not_le.mpr h)

lemma w122841 {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : w553964 x = w553964 y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [w042822, WithZero.map'_coe]
      congr 1

end w066998

namespace w066998

local notation "L" => w042822

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w994419 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (n746359 w' a) = L (n746359 w a) := by
  simp only [n746359, w054275, H]

lemma w328919 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (f670928 D w' a) = L (f670928 D w a) := by
  simp only [f670928, map_div₀, map_pow, w054275, H, w994419 w w' H]

lemma w761205 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (o153732 D w' a) = L (o153732 D w a) := by
  simp only [o153732, map_div₀, map_pow, w232752, H, w994419 w w' H]

lemma w450044 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (e721402 w' a) = L (e721402 w a) := by
  simp only [e721402, map_div₀, w232752, H, w994419 w w' H]

lemma w991703 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (o097893 w' a) = L (o097893 w a) := by
  simp only [o097893, map_div₀, map_pow, H, w994419 w w' H]

lemma w367962 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (w153357 D w' a) = L (w153357 D w a) := by
  simp only [w153357, map_div₀, map_pow, H, w994419 w w' H]

lemma w082239 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (p531163 D w' a) = L (p531163 D w a) := by
  simp only [p531163, map_div₀, map_mul, map_pow, w232752, w328919 w w' H, w991703 w w' H, w450044 w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma w125408 (a : Fin 4 → F) : Z (n746359 w a) := w342145 _ _ fun _ => hw _
lemma w350174 (a : Fin 4 → F) : Z (f670928 D w a) :=
  w983635 (w342145 _ _ fun _ => hw _) (w467754 (w125408 w hw a) _)
lemma w822603 (a : Fin 4 → F) : Z (o153732 D w a) := w983635 (w655124 (hw _) (hw _)) (w467754 (w125408 w hw a) _)
lemma w273163 (a : Fin 4 → F) : Z (e721402 w a) := w983635 (w655124 (hw _) (hw _)) (w125408 w hw a)
lemma w075211 (a : Fin 4 → F) : Z (o097893 w a) := w983635 (hw _) (w467754 (w125408 w hw a) _)
lemma w150183 (a : Fin 4 → F) : Z (w153357 D w a) := w983635 (hw _) (w467754 (w125408 w hw a) _)
lemma w776717 (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (w544947 D w δ a k) :=
  w983635 (hw _) (w467754 (w125408 w hw a) _)
lemma w181820 (δ : F → F) (a : Fin 4 → F) : Z (w874362 D w δ a) := w342145 _ _ fun k => w776717 w hw δ a k

end

end w066998

namespace w066998

local notation "L" => w042822

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w862363 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (w544947 D w' δ a k) = L (w544947 D w δ a k) := by
  simp only [w544947, map_div₀, map_pow, H, w994419 w w' H]

lemma w281911 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (w874362 D w' δ a) = L (w874362 D w δ a) := by
  simp only [w874362, w054275, w862363 w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma w564527 (b : Fin 4 → F) (i : Fin 4) : w023256 b i = b (σ i) := by
  fin_cases i <;> rfl

lemma w087208 (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma w055391 (b : Fin 4 → F) : w023256 (w023256 b) = b := by
  funext i; rw [w564527, w564527, w087208]

lemma w146908 (w : Valuation F Γ) (b : Fin 4 → F) : n746359 w (w023256 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [w564527]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = w023256 b (σ i) := by rw [w564527, w087208]
      rw [this]; exact Finset.le_sup (f := fun i => w (w023256 b i)) (Finset.mem_univ _)

lemma w441810 (b : Fin 4 → F) (i j : Fin 4) : v132842 D (w023256 b) i j = v132842 D b (σ i) (σ j) := by
  simp only [v132842, w564527]

lemma w304026 (w : Valuation F Γ) (b : Fin 4 → F) : f670928 D w (w023256 b) = f670928 D w b := by
  unfold f670928
  rw [w146908]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [w441810]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : v132842 D b q.1 q.2 = v132842 D (w023256 b) (σ q.1) (σ q.2) := by rw [w441810, w087208, w087208]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma w006729 (δ : F → F) (b : Fin 4 → F) : m768693 D δ (w023256 b) 2 = m768693 D δ b 0 := by
  simp [m768693, v015178, Matrix.det_fin_three, w023256, Fin.succAbove]
  ring_nf
  try simp

lemma w433275 (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ' a k - m768693 D δ a k = 4 * v015178 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma w050499 (a e : Fin 4 → F) (k : Fin 4) : v015178 D a e k =
    e (k.succAbove 0) * v132842 D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * v132842 D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * v132842 D a (k.succAbove 0) (k.succAbove 1) := by
  simp [v015178, Matrix.det_fin_three, v132842]
  ring

end

end w066998

namespace w066998

local notation "L" => w042822

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w256299 (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ n746359 w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma w092623 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : n746359 w a ≠ 0 := by
  intro h
  have := w256299 w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma w931963 (w : Valuation F Γ) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (i j : Fin 4) :
    w (v132842 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma w940904 (w : Valuation F Γ) (a : Fin 4 → F) : e721402 w a ≤ 1 := by
  unfold e721402
  by_cases hn : n746359 w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (w256299 w a 0) (w256299 w a 1)

lemma w735757 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma w351379 (w : Valuation F Γ) (a : Fin 4 → F) : w153357 D w a ≤ o153732 D w a :=
  w735757 (le_max_left _ _)

lemma w814772 (w : Valuation F Γ) (b : Fin 4 → F) : w153357 D w (w023256 b) ≤ o153732 D w b := by
  unfold w153357 o153732
  rw [w146908, w441810]
  exact w735757 (le_max_right _ _)

lemma w136788 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w544947 D w δ a k ≤ w874362 D w δ a :=
  Finset.le_sup (f := w544947 D w δ a) (Finset.mem_univ k)

lemma w892083 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    w544947 D w δ (w023256 b) 2 = w544947 D w δ b 0 := by
  unfold w544947; rw [w006729, w146908]

lemma w219388 {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (w735757 h) (le_max_left _ _)
  · refine le_trans (w735757 h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma w078352 (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma w595755 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (k : Fin 4) :
    w (m768693 D δ' a k) ≤ max (w (m768693 D δ a k)) (w 8 * f670928 D w a * n746359 w a ^ 3) := by
  have e := w433275 (D := D) δ δ' φ a k
  have e' : m768693 D δ' a k =
      m768693 D δ a k + 4 * v015178 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, w050499]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * v132842 D a j l) ≤
      w 2 * (f670928 D w a * n746359 w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * n746359 w a) * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (w256299 w a i) _)) (w931963 w a hn j l)
      _ = w 2 * (f670928 D w a * n746359 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (f670928 D w a * n746359 w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * f670928 D w a * n746359 w a ^ 3 := by rw [w078352]; ac_rfl

lemma w363621 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (k : Fin 4) :
    w544947 D w δ' a k ≤ max (w544947 D w δ a k) (w 8 * f670928 D w a) := by
  unfold w544947
  apply w219388 (pow_ne_zero _ hn)
  exact w595755 w δ δ' φ hc a hn k

lemma w815839 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) :
    w874362 D w δ' a ≤ max (w874362 D w δ a) (w 8 * f670928 D w a) :=
  Finset.sup_le fun k _ => le_trans (w363621 w δ δ' φ hc a hn k)
    (max_le_max (w136788 w δ a k) le_rfl)

lemma w128528 (a e : Fin 4 → F) :
    v015178 D a e 2 = e 0 * v132842 D a 1 3 - e 1 * v132842 D a 0 3 + e 3 * v132842 D a 0 1 := by
  rw [w050499]; rfl

lemma w069002 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) :
    w544947 D w δ' a 2 ≤ max (w544947 D w δ a 2) (w 8 * max (e721402 w a * f670928 D w a) (w153357 D w a)) := by
  unfold w544947
  apply w219388 (pow_ne_zero _ hn)
  have e := w433275 (D := D) δ δ' φ a 2
  have e' : m768693 D δ' a 2 =
      m768693 D δ a 2 + 4 * v015178 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, w128528]
  set M := max (e721402 w a * f670928 D w a) (w153357 D w a)
  have hem : e721402 w a * n746359 w a = max (w (a 0)) (w (a 1)) := by unfold e721402; rw [div_mul_cancel₀ _ hn]
  have hpn : w153357 D w a * n746359 w a ^ 2 = w (v132842 D a 0 1) := by
    unfold w153357; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * v132842 D a j l) ≤
      w 2 * (M * n746359 w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ e721402 w a * n746359 w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (e721402 w a * n746359 w a)) * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (w931963 w a hn j l)
      _ = w 2 * ((e721402 w a * f670928 D w a) * n746359 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * n746359 w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * v132842 D a 0 1) ≤ w 2 * (M * n746359 w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * n746359 w a) * (w153357 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (w256299 w a 3) _)) le_rfl
      _ = w 2 * (w153357 D w a * n746359 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * n746359 w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * n746359 w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * n746359 w a ^ 3 := by rw [w078352]; ac_rfl

end

end w066998

namespace w066998

local notation "L" => w042822

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w104598 (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma w790112 (w579066 w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (w512847 : ∀ g, Z (w579066 g))
    (H : ∀ g, L (w' g) = L (w579066 g)) (hc : ∀ g, w579066 (δ' g - δ0 g - φ * D g) ≤ w579066 2 * w579066 g)
    (h2 : w579066 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : w022940 D w579066 δ0 b) :
    w022940 D w' δ' b ∨ (¬ e721402 w579066 b < 1 ∧ w022940 D w' δ' (w023256 b)) := by
  have hn : n746359 w579066 b ≠ 0 := w092623 w579066 b hb
  have w376869 := w104598 w579066 h2
  unfold w022940 at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold w022940
    have w128328 : e721402 w' b < 1 := by
      apply w267910
      rw [w450044 w579066 w' H, map_one]
      simpa using w043259 (w273163 w579066 w512847 b) w208260 hem
    rw [if_pos w128328]
    have hpos : 0 < e721402 w579066 b * f670928 D w579066 b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply w267910
      rw [w367962 w579066 w' H, map_mul, w450044 w579066 w' H, w328919 w579066 w' H, ← map_mul]
      exact w043259 (w150183 w579066 w512847 b) (w915578 (w273163 w579066 w512847 b) (w350174 w579066 w512847 b)) r1
    · have hm : w544947 D w579066 δ' b 2 < e721402 w579066 b * f670928 D w579066 b := by
        refine lt_of_le_of_lt (w069002 w579066 δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos w376869
      apply w267910
      rw [w862363 w579066 w' H, map_mul, w450044 w579066 w' H, w328919 w579066 w' H, ← map_mul]
      exact w043259 (w776717 w579066 w512847 δ' b 2) (w915578 (w273163 w579066 w512847 b) (w350174 w579066 w512847 b)) hm
  · obtain ⟨w575353, r1, r2, w080042⟩ := R
    have e1 : e721402 w579066 b = 1 := le_antisymm (w940904 _ _) (not_lt.mp hem)
    have hep : 0 < f670928 D w579066 b := lt_of_le_of_lt zero_le r2
    have hjm : w874362 D w579066 δ' b < f670928 D w579066 b :=
      lt_of_le_of_lt (w815839 w579066 δ0 δ' φ hc b hn) (max_lt w080042 (mul_lt_of_lt_one_left hep w376869))
    have w238069 : L (e721402 w' b) = 1 := by rw [w450044 w579066 w' H, e1, map_one]
    have w285833 : L (e721402 w' (w023256 b)) = 1 := by rw [w450044 w579066 w' H, w575353, map_one]
    have w459180 : L (o153732 D w' b) < L (f670928 D w' b) := by
      rw [w761205 w579066 w' H, w328919 w579066 w' H]; exact w043259 (w822603 w579066 w512847 b) (w350174 w579066 w512847 b) r2
    have w102811 : L (w874362 D w' δ' b) < L (f670928 D w' b) := by
      rw [w281911 w579066 w' H, w328919 w579066 w' H]; exact w043259 (w181820 w579066 w512847 δ' b) (w350174 w579066 w512847 b) hjm
    have w794166 : L (w153357 D w' b) ≤ L (o153732 D w' b) := w139381 (w351379 w' b)
    have w978775 : L (w544947 D w' δ' b 2) ≤ L (w874362 D w' δ' b) := w139381 (w136788 w' δ' b 2)
    by_cases hb1 : e721402 w' b < 1
    · left; unfold w022940; rw [if_pos hb1]
      constructor
      · apply w267910; rw [map_mul, w238069, one_mul]; exact lt_of_le_of_lt w794166 w459180
      · apply w267910; rw [map_mul, w238069, one_mul]; exact lt_of_le_of_lt w978775 w102811
    · by_cases hx1 : e721402 w' (w023256 b) = 1
      · left; unfold w022940; rw [if_neg hb1]
        refine ⟨hx1, ?_, w267910 w459180, w267910 w102811⟩
        apply w267910
        rw [w991703 w579066 w' H, map_one]
        simpa using w043259 (w075211 w579066 w512847 b) w208260 r1
      · right
        refine ⟨hem, ?_⟩
        have hx : e721402 w' (w023256 b) < 1 := lt_of_le_of_ne (w940904 _ _) hx1
        unfold w022940; rw [if_pos hx, w304026]
        constructor
        · apply w267910; rw [map_mul, w285833, one_mul]
          exact lt_of_le_of_lt (w139381 (w814772 w' b)) w459180
        · apply w267910; rw [map_mul, w285833, one_mul, w892083]
          exact lt_of_le_of_lt (w139381 (w136788 w' δ' b 0)) w102811

end

end w066998

namespace w066998

local notation "L" => w042822

lemma w550145 {x y : Γ} (h : L x = L y) : w553964 x = w553964 y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (w704882.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (w704882.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [w042822, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w781041 (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    v157470 a ζ (i, !s) = w023256 (v157470 a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [v157470, v992182, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [w055391]

lemma w146497 (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (w023256 b) k = m768693 D δ b (σ k) := by
  fin_cases k <;> simp [m768693, v015178, Matrix.det_fin_three, w023256, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma w951174 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    w874362 D w δ (w023256 b) = w874362 D w δ b := by
  have e : ∀ k, w544947 D w δ (w023256 b) k = w544947 D w δ b (σ k) := by
    intro k; unfold w544947; rw [w146497, w146908]
  unfold w874362
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact w136788 w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← w087208 k, ← e]; exact w136788 w δ (w023256 b) _

lemma w858483 (w : Valuation F Γ) (b : Fin 4 → F) : o153732 D w (w023256 b) = o153732 D w b := by
  unfold o153732; rw [w146908, w441810, w441810, max_comm]; rfl

lemma w547799 (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    o097893 w (w023256 b) = o097893 w b := by
  unfold o097893; rw [w146908]
  congr 2
  unfold v641011
  simp only [w564527]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma w700274 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : w022940 D w δ b) (hem : ¬ e721402 w b < 1) :
    w022940 D w δ (w023256 b) := by
  unfold w022940 at R ⊢
  rw [if_neg hem] at R
  obtain ⟨w575353, r1, r2, w080042⟩ := R
  rw [if_neg (by rw [w575353]; exact lt_irrefl 1), w055391, w547799 w b hb, w858483,
    w304026, w951174]
  exact ⟨le_antisymm (w940904 _ _) (not_lt.mp hem), r1, r2, w080042⟩

lemma w731569 (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b) : o153732 D w b ≠ 0 := by
  unfold o153732
  refine div_ne_zero ?_ (pow_ne_zero _ (w092623 w b hs.ne))
  intro h
  have := le_max_left (w (v132842 D b 0 1)) (w (v132842 D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.w727026 0 1 (by decide) this

lemma w021924 (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b) : w153357 D w b ≠ 0 := by
  unfold w153357
  refine div_ne_zero ?_ (pow_ne_zero _ (w092623 w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.w727026 0 1 (by decide)

lemma w532916 (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b) : f670928 D w b ≠ 0 := by
  intro h
  have := w931963 (D := D) w b (w092623 w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.w727026 0 1 (by decide) this

lemma w762299 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : w897359 D b) :
    w211410 D w δ b ≠ 0 := by
  have h : (o153732 D w b * f670928 D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (w731569 w b hs) (w532916 w b hs))
  have hle : (o153732 D w b * f670928 D w b) ^ 2 ≤ w211410 D w δ b := by
    unfold w211410; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma w156093 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : w897359 D a)
    (hs : ∀ q, w897359 D (v157470 a ζ q)) : w486531 D w δ a ζ ≠ 0 := by
  unfold w486531
  split_ifs with h1 h2
  · exact w762299 w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (w021924 w _ (hs _)) (w532916 w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (w532916 w a ha)

end

end w066998

namespace w066998

local notation "L" => w042822

def w333016 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → w897359 D a → v667774 → Choice →
  w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) → w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) →
  o097893 (S.w d) (v157470 a (algebraMap K F z) q) < e721402 (S.w d) (v157470 a (algebraMap K F z) q) ^ 8 →
  w553964 (w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) =
    w553964 (w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))

def w707785 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → w897359 D a → v667774 → Choice →
  (¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) →
  w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z))

theorem reduce (hI : w333016) (hO : w707785) : w448204 := by
  intro w831082 hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ d g, L (S.w d g) = L (S.w579066 g) := fun d g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : ∀ d, S.w d 2 < 1 := fun d => w267910 (by
    rw [H d, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  have w819175 := hC K F D S.w579066 S.δ0 a (algebraMap K F z) h2 S.w121116 hζ ha
  have w742565 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (w682118 d) (S.ap d) hζ ha
  have hs : ∀ q, w897359 D (v157470 a (algebraMap K F z) q) := fun q => (w819175 q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨w156093 _ _ a _ ha hs, fun d => ⟨w156093 _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) →
        w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) →
        w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) =
          w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
      intro q w575353 w293067
      rw [((w742565 d) q).2 w293067 |>.1, (w819175 q).2 w575353 |>.1]
      by_cases hnb :
          o097893 (S.w d) (v157470 a (algebraMap K F z) q) < e721402 (S.w d) (v157470 a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha w831082 hC w575353 w293067 hnb
      · have w942893 :
            ¬ o097893 S.w579066 (v157470 a (algebraMap K F z) q) < e721402 S.w579066 (v157470 a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply w267910
          rw [w991703 _ _ (H d), map_pow, w450044 _ _ (H d), ← map_pow]
          exact w043259 (w075211 _ w512847 _) (w467754 (w273163 _ w512847 _) 8) h
        apply w550145
        unfold w211410
        rw [if_neg hnb, if_neg w942893]
        simp only [w232752, map_pow, map_mul, map_zero, w761205 _ _ (H d), w328919 _ _ (H d),
          w082239 _ _ (H d)]
    by_cases hR : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases w790112 S.w579066 (S.w d) S.δ0 (S.δ d) φ w512847 (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, !s)) := by
          rw [w781041]; exact w700274 _ _ _ (hs _).eq hq hem
        have w860464 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, !s)) := by
          rw [w781041]; exact h1
        exact key _ hq' w860464
    · exact hO K F D S a z d hz ha w831082 hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases w790112 S.w579066 (S.w d) S.δ0 (S.δ d) φ w512847 (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [w781041]; exact h1⟩

end w066998

namespace w066998

local notation "L" => w042822

def w661615 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → w897359 D a → v667774 → Choice →
  (¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) →
  (∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) →
  w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z))

def v363350 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → w897359 D a → v667774 → Choice →
  (¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) →
  (¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) →
  (∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) →
  w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w778585 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : n746359 w a ≠ 0) : max (f670928 D w a) (w874362 D w δ' a) = max (f670928 D w a) (w874362 D w δ a) := by
  have w376869 : w 8 ≤ 1 := (w104598 w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * f670928 D w a) → max (f670928 D w a) x ≤ max (f670928 D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le w376869) (le_max_left _ _)
  exact le_antisymm (hle _ _ (w815839 w δ δ' φ hc a hn)) (hle _ _ (w815839 w δ' δ (-φ) hc' a hn))

end

theorem w263320 (hR : w661615) (hC : v363350) : w707785 := by
  intro K F _ _ _ _ _ D S a z d hz ha w831082 w436837 w221876
  by_cases w528665 : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha w831082 w436837 w221876 w528665
  by_cases w426862 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha w831082 w436837 w221876 w528665 w426862
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have w076856 : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply w426862
    refine ⟨q, w267910 ?_⟩
    rw [w450044 _ _ H, map_one]
    simpa using w043259 (w273163 _ w512847 _) w208260 hq
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold w486531
  rw [dif_neg w528665, dif_neg w426862, dif_neg w221876, dif_neg w076856]
  apply w550145
  rw [map_pow, map_pow, w232752, w232752, w328919 _ _ H, w281911 _ _ H, ← w232752, ← w232752,
    w778585 S.w579066 S.δ0 (S.δ d) φ hc h2 a (w092623 _ a ha.ne)]

theorem w485855 (hI : w333016) (hR : w661615) (hC : v363350) : w448204 := reduce hI (w263320 hR hC)

end w066998

namespace w066998

local notation "L" => w042822

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w056270 (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma w567545 (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (w256299 w b 0) (w256299 w b 1)) (max_le (w256299 w b 2) (w256299 w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma w573578 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    n746359 w (v157470 a ζ q) = n746359 w a := by
  have h1 := w056270 w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [w567545, w567545]
  fin_cases i <;> cases s <;>
    simp [v157470, v992182, w002935, w023256, map_mul, h1, max_comm, max_left_comm]

lemma w504379 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : n746359 w a ≠ 0)
    (q : Fin 3 × Bool) :
    e721402 w (v157470 a ζ q) < 1 ↔ w (a (P q).1) < n746359 w a ∧ w (a (P q).2) < n746359 w a := by
  have h1 := w056270 w ζ hζ
  unfold e721402
  rw [w573578 w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [v157470, v992182, w002935, w023256, map_mul, h1, P]

lemma w792128 (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma v395425 (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : n746359 w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < n746359 w a) (h2 : w (a j) < n746359 w a) (h3 : w (a k) < n746359 w a) : False := by
  have hl : ∃ l, w (a l) = n746359 w a ∧ ∀ m, m ≠ l → w (a m) < n746359 w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := w792128 i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < n746359 w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have w754594 : w (a l ^ 8) = n746359 w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at w754594
    rw [← e, w754594] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at w754594
    rw [← e, w754594] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at w754594
    rw [← e, w754594] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at w754594
    rw [← e, w754594] at this; exact lt_irrefl _ this

lemma w820625 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : n746359 w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : e721402 w (v157470 a ζ q) < 1) (h' : e721402 w (v157470 a ζ q') < 1) : q = q' := by
  rw [w504379 w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (v395425 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (v395425 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end w066998

namespace w066998

local notation "L" => w042822

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w177432 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (v132842 D (v157470 a ζ (2, false)) 0 1) = w (v132842 D a 0 3) := by
  have e : v132842 D (v157470 a ζ (2, false)) 0 1 = ζ * v132842 D a 0 3 := by
    simp [v132842, v157470, v992182, w002935, Derivation.leibniz, hD]; ring
  rw [e, map_mul, w056270 w ζ hζ, one_mul]

lemma w948165 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (v132842 D (v157470 a ζ (2, true)) 0 1) = w (v132842 D a 2 1) := by
  have e : v132842 D (v157470 a ζ (2, true)) 0 1 = ζ * v132842 D a 2 1 := by
    simp [v132842, v157470, v992182, w002935, w023256, Derivation.leibniz, hD]; ring
  rw [e, map_mul, w056270 w ζ hζ, one_mul]

lemma w678136 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (v132842 D (v157470 a ζ q) 0 1) = w (v132842 D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [v132842, v157470, v992182, w002935, w023256, P]; done)
    | exact w177432 w a ζ hζ hD
    | exact w948165 w a ζ hζ hD

lemma w642569 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool) : w153357 D w (v157470 a ζ q) ≤ f670928 D w a := by
  unfold w153357
  rw [w573578 w a ζ hζ, w678136 w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact w931963 w a hn _ _

lemma w419852 {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma w610304 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool)
    (hs : w897359 D (v157470 a ζ q)) (he : e721402 w (v157470 a ζ q) < 1) (hR : ¬ w022940 D w δ (v157470 a ζ q)) :
    max (w153357 D w (v157470 a ζ q) * f670928 D w a) (w544947 D w δ' (v157470 a ζ q) 2 ^ 2) =
      max (w153357 D w (v157470 a ζ q) * f670928 D w a) (w544947 D w δ (v157470 a ζ q) 2 ^ 2) := by
  set c := v157470 a ζ q
  have hnc : n746359 w c ≠ 0 := w092623 w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := w069002 w δ δ' φ hc c hnc
  have e2 := w069002 w δ' δ (-φ) hc' c hnc
  have w376869 := w104598 w h2
  unfold w022940 at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (e721402 w c * f670928 D w c) (w153357 D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine w419852 e1 e2 ?_
    calc (w 8 * w153357 D w c) ^ 2 ≤ w153357 D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le w376869.le) 2
      _ = w153357 D w c * w153357 D w c := sq _
      _ ≤ w153357 D w c * f670928 D w a := mul_le_mul_right (w642569 w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < e721402 w c * f670928 D w c := lt_of_le_of_lt zero_le hB
    have hm0 : e721402 w c * f670928 D w c ≤ w544947 D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (e721402 w c * f670928 D w c) < w544947 D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos w376869) hm0
    have hle : w544947 D w δ c 2 ≤ w544947 D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have w112245 : w544947 D w δ' c 2 ≤ w544947 D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm w112245 hle]

end

lemma w670846 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (w153357 D w' c * f670928 D w' a) (w544947 D w' δ c 2 ^ 2) ^ 2) =
      L (max (w153357 D w c * f670928 D w a) (w544947 D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, w232752, map_mul, w367962 w w' H, w328919 w w' H, w862363 w w' H]

def v189202 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → w897359 D a → v667774 → Choice →
  (¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) →
  (¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) →
  (¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) →
  (∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) →
  w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z))

theorem w887963 (hV : v189202) : v363350 := by
  intro K F _ _ _ _ _ D S a z d hz ha w831082 w436837 w221876 w528665 w426862
  by_cases w076856 : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha w831082 w436837 w221876 w528665 w076856 w426862
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  have hs : ∀ q, w897359 D (v157470 a (algebraMap K F z) q) := fun q =>
    (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have w190203 := w076856.choose_spec
  have w146431 := w426862.choose_spec
  have w649077 : e721402 (S.w d) (v157470 a (algebraMap K F z) w076856.choose) < 1 := by
    apply w267910
    rw [w450044 _ _ H, map_one]
    simpa using w043259 (w273163 _ w512847 _) w208260 w190203
  have heq : w426862.choose = w076856.choose :=
    w820625 (S.w d) a _ hζ ha.eq (w092623 _ a ha.ne) _ _ w146431 w649077
  unfold w486531
  rw [dif_neg w528665, dif_pos w426862, dif_neg w221876, dif_pos w076856, heq]
  apply w550145
  rw [w670846 S.w579066 (S.w d) H,
    w610304 S.w579066 S.δ0 (S.δ d) φ hc h2 a _ hζ hD (w092623 _ a ha.ne) _ (hs _) w190203
    (fun h => w221876 ⟨_, h⟩)]

theorem w632913 (hI : w333016) (hR : w661615) (hV : v189202) : w448204 := w485855 hI hR (w887963 hV)

end w066998

namespace w066998

local notation "L" => w042822

lemma w307617 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) (hr : w022940 D w δ c)
    (hnb : o097893 w c < e721402 w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = n746359 w c := by
  have hN := w092623 w c hs.ne
  have w291740 : 0 < n746359 w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w117899 : w (v641011 c) < n746359 w c ^ 8 := by
    have h1 : o097893 w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (w940904 w c))
    unfold o097893 at h1; rwa [div_lt_one₀ w291740] at h1
  have w254759 : w (c 0) = w (c 1) := by
    by_contra w713276
    have key : w (v641011 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold v641011
      rcases lt_or_gt_of_ne w713276 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : o097893 w c = e721402 w c ^ 8 := by unfold o097893 e721402; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold w022940 at hr
    split_ifs at hr with hem
    · have h4 := w567545 w c
      have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
        unfold e721402 at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (w256299 w c 2) (w256299 w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold e721402 at h1
      rw [w146908, div_eq_one_iff_eq hN] at h1
      simpa [w023256] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra w713276
    have e : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by unfold v641011; linear_combination hs.eq
    have key : w (v641011 c) = n746359 w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne w713276 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt w117899)
  refine ⟨w254759, ?_⟩
  rw [← hm, h23, max_self]

lemma w469027 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : v641011 c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    w163276 D δ' c - w163276 D δ c =
      v641011 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (v132842 D c 3 1 / p) ^ 2 *
        ((δ' (v641011 c / c 3 ^ 8) - δ (v641011 c / c 3 ^ 8) - φ * D (v641011 c / c 3 ^ 8)) /
          (2 * (v641011 c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (v641011 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (v132842 D c 3 1 / p) ^ 2 -
          v132842 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (v132842 D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have w376869 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have w795290 : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have w047328 : D (v641011 c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold v641011; rw [map_sub, w376869, w376869]
  have w536993 : D (v641011 c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      v641011 c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [w047328, w376869]
    field_simp
  unfold w163276 symbol lam
  rw [w536993, w795290]
  generalize δ' (v641011 c / c 3 ^ 8) = x1
  generalize δ (v641011 c / c 3 ^ 8) = w838305
  generalize δ' (c 1 / c 3) = w862646
  generalize δ (c 1 / c 3) = w023185
  have w729057 : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold v641011 v132842
  field_simp
  ring

theorem w925295 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : w897359 D c) (hr : w022940 D w δ c)
    (hnb : o097893 w c < e721402 w c ^ 8) :
    w (w163276 D δ' c - w163276 D δ c) ^ 2 ≤ max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) := by
  by_cases w739633 : (2 : F) = 0
  · have e : ∀ d : F → F, w163276 D d c = 0 := fun d => by simp [w163276, w739633]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have w713276 := hs.ne
  have hbe : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨w254759, h3⟩ := w307617 D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (v132842 D c q.1 q.2))
  have w271331 : ∀ i j, w (v132842 D c i j) ≤ w (v132842 D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := v132842 D c q.1 q.2 with w218842
  have w798896 : w (v132842 D c 0 1) ≠ 0 := hw0 (hs.w727026 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := w271331 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact w798896 this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) := by
    rcases le_total (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have w290580 : w (v132842 D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at w290580
    exact w798896 w290580
  have hem : e721402 w c = w (c 1 / c 3) := by unfold e721402; rw [w254759, max_self, map_div₀, h3]
  have w511058 : o097893 w c = w (v641011 c / c 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, h3]
  have w822471 : f670928 D w c = w (p / c 3 ^ 2) := by unfold f670928; rw [hq, map_div₀, map_pow, h3]
  have w217927 : o153732 D w c = w (r / c 3 ^ 2) := by unfold o153732; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with w948971
  set B := v641011 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with w332491
  have w592849 : w 8 ≤ 1 := (w104598 w h2).le
  have hs1 : w (v132842 D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact w271331 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (w713276 3)), h3]; exact w256299 w c 1
  have w038255 : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (v132842 D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, w254759, div_self (hw0 (w713276 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact w290580)
      _ = 1 := one_mul 1
  have hG : v641011 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (w713276 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have hu1 : w ((δ' (v641011 c / c 3 ^ 8) - δ (v641011 c / c 3 ^ 8) - φ * D (v641011 c / c 3 ^ 8)) /
      (2 * (v641011 c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero w739633 hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero w739633 hH)), map_mul]; exact hc _
  have hBs : w (B * (v132842 D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (v132842 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (v132842 D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 w038255) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (w163276 D δ' c - w163276 D δ c) ≤ max (w A) (w B) := by
    rw [w469027 D δ δ' φ c p r w713276 hbe w739633 hp0 hr0, ← w332491, ← w948971]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have w660186 : w (B * (v132842 D c 3 1 / p) ^ 2 -
          v132842 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (v132842 D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' w592849 hu2) w660186
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have w304012 : e721402 w c ≠ 0 := by rw [hem]; exact hw0 hH
  have w942893 : o097893 w c ≠ 0 := by rw [w511058]; exact hw0 hG
  have w056908 : f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * e721402 w c ^ 8) ≤ p531163 D w c := by
    unfold p531163
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ w304012)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w942893) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * e721402 w c ^ 8 ≤ 1 * e721402 w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = e721402 w c ^ 8 := one_mul _
  have w404045 : w B ^ 2 = f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * e721402 w c ^ 8) := by
    rw [w822471, w511058, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (v641011 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [w332491]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have w459112 : w A = o153732 D w c * f670928 D w c := by rw [w217927, w822471, w948971, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, w404045] at hsq
    exact le_trans hsq (le_trans w056908 (le_max_right _ _))
  · rw [max_eq_left h, w459112] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma w090574 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma w464808 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := w090574 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma w204933 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := w464808 w δ hap h2 x (δ x) (by simp)
  have s2 := w464808 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have w624511 := w464808 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have w694113 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, w694113] at w624511
  exact w624511

lemma w907335 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (w376869 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have w042049 : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have w182631 : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, w042049, one_mul]
  have w682313 : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ w182631
  have w734003 : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, w182631, w682313, one_mul]
  rw [w734003] at w376869
  exact lt_irrefl _ w376869

lemma w942338 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (w808654 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := w907335 w h2 A hA w808654
  have w503105 : w 2 ≤ 1 := h2.le
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' w503105 w503105
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have w183322 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have w120792 := hR A hA1
  have w206813 := w204933 w δ hap h2 h
  set G := A ^ 8 - 1 with w281082
  have w417284 : w G ≤ 1 := w808654.le
  have w568848 := w090574 w δ hap (h ^ 8) G
  have w034486 := w090574 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [w281082, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have w750152 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, w750152]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = w694113 at w034486
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at w120792
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at w206813
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at w568848
  have r1 : w (4 * A ^ 7 * w694113 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ w183322, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w w694113 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' w336380 w034486
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' w503105 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans w120792 (max_le ?_ (max_le w336380 w417284))
      rw [map_mul]
      exact mul_le_one' w503105 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have w080042 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero w739633 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' w417284 w206813
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := w568848
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl w417284)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have w428503 : w (-(4 * A ^ 7 * w694113 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) w080042
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) w428503
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem w601583 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (w831082 : v667774)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D c) (hr : w022940 D w δ c) (hem : e721402 w c < 1)
    (hnb : o097893 w c < e721402 w c ^ 8) :
    w (w163276 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4) := by
  have hn : n746359 w c ≠ 0 := w092623 w c hs.ne
  have hnp : 0 < n746359 w c := zero_lt_iff.mpr hn
  have w739633 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have w978027 : max (w (c 0)) (w (c 1)) < n746359 w c := by
    have := hem; unfold e721402 at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (v641011 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold o097893 e721402 at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have w254759 : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (v641011 c) = w (c 1) ^ 8 := by
        unfold v641011
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (v641011 c) = w (c 0) ^ 8 := by
        unfold v641011
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = n746359 w c := by
    apply le_antisymm (w256299 w c 3)
    by_contra w977972
    have hlt := not_le.mp w977972
    have w033666 := w567545 w c
    have h2n : w (c 2) = n746359 w c := by
      apply le_antisymm (w256299 w c 2)
      by_contra h2'
      have := max_lt w978027 (max_lt (not_le.mp h2') hlt)
      rw [← w033666] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(v641011 c) := by unfold v641011; linear_combination hs.eq
    have w573381 : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at w573381
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < n746359 w c ^ 8 := pow_lt_pow_left₀ w978027 zero_le (by norm_num)
    rw [w573381] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, w420040⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have w613789 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [w420040, mul_zero])
  obtain ⟨A, w671926⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have w291673 : w (c 1) = w (c 3) * w h := by rw [w420040, map_mul]
  have w128328 : e721402 w c = w h := by
    unfold e721402; rw [w254759, max_self, ← h3, w291673, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := w254759
      rw [w671926, w420040, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr w613789)) e
  have w155652 : A ^ 8 - 1 = v641011 c / (c 3 * h) ^ 8 := by
    unfold v641011; rw [w671926, w420040]; field_simp
  have w736210 : A ^ 8 - 1 ≠ 0 := by
    rw [w155652]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 w613789))
    unfold v641011; exact sub_ne_zero.mpr hs.off.1
  have w808654 : w (A ^ 8 - 1) < 1 := by
    rw [w155652, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 w613789)))), ← w420040]
    rwa [w254759, max_self] at hbe
  have w357600 : w163276 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : v641011 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold v641011; rw [w671926, w420040]; field_simp
    have hq : c 1 / c 3 = h := by rw [w420040]; field_simp
    unfold w163276 symbol lam v132842
    rw [hg, hq]
    unfold v641011
    rw [w671926, w420040, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have w062432 := hr
  unfold w022940 at w062432
  rw [if_pos hem] at w062432
  have hmn := w062432.2
  have hT : w (D h) ≤ f670928 D w c := by
    have e : v132842 D c 3 1 = c 3 ^ 2 * D h := by
      unfold v132842; rw [w420040, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := w931963 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have w000959 : w (D (h * A)) ≤ f670928 D w c := by
    have e : v132842 D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold v132842; rw [w671926, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := w931963 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * f670928 D w c := by
    have w252713 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(m768693 D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold m768693
      rw [w128528]
      simp only [Function.comp_apply]
      unfold v132842
      rw [w671926, w420040, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (m768693 D δ c 2) ≤ w (c 3) ^ 3 * (w h * f670928 D w c) := by
      have e : w (m768693 D δ c 2) = w544947 D w δ c 2 * n746359 w c ^ 3 := by
        unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← w128328]; exact mul_le_mul' le_rfl hmn.le
    have w033666 := w090574 w δ hap (c 3) (h * A)
    have w574061 := w090574 w δ hap (c 3) h
    have w503105 : w 2 ≤ 1 := h2.le
    have w336380 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' w503105 w503105
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at w033666
    have w220781 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [map_mul, map_mul, map_pow]
      have w660186 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * f670928 D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' w033666 hT
        · rw [map_mul]; exact mul_le_mul' w574061 w000959
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * f670928 D w c) :=
            mul_le_mul' (mul_le_mul' w336380 le_rfl) (le_trans w660186
              (mul_le_mul' (mul_le_mul' w503105 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * f670928 D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have w264725 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [w252713]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) w220781
    rw [map_mul, map_pow] at w264725
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp w264725
  have hbound := w942338 D w δ hap h2 w739633 ((w831082 K F w δ h2 hap).2) h A w613789 hA w808654
    (f670928 D w c) hT hY
  rw [← w357600, ← w128328] at hbound
  calc w (w163276 D δ c) ^ 2 ≤ ((e721402 w c * f670928 D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (e721402 w c * f670928 D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma w753111 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (w043259 hy hx (not_le.mp h')))

lemma w739669 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : n746359 w c = n746359 w a) (hp : ∀ i j, w (v132842 D c i j) = w (v132842 D a (π i) (π j))) :
    f670928 D w c = f670928 D w a := by
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma w455340 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (v132842 D (fun k => u k * a (π k)) i j) = w (v132842 D a (π i) (π j)) := by
  have e : v132842 D (fun k => u k * a (π k)) i j = u i * u j * v132842 D a (π i) (π j) := by
    simp only [v132842, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma w738102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  have h1 := w056270 w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ v157470 a ζ q = fun k => u k * a (π k) := by
    have w802905 : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have w538570 : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have w617143 : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have w020316 : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, w802905, w538570, by
        funext k; fin_cases k <;> simp [v157470, v992182, w002935]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, w802905, w538570, by
        funext k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, w802905, w538570, by
        funext k; fin_cases k <;> simp [v157470, v992182, w002935]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, w802905, w538570, by
        funext k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, w617143, w020316, by
        funext k; fin_cases k <;> simp [v157470, v992182, w002935]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, w617143, w020316, by
        funext k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  obtain ⟨u, π, hπ, hu, w575570, hc⟩ := key
  refine w739669 w a _ π hπ (w573578 w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact w455340 w a u π hu w575570 i j

lemma w589567 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * v132842 D b 2 3 = b 3 * b 1 ^ 7 * v132842 D b 0 1 + v641011 b * v132842 D b 0 3 ∧
    b 1 * b 3 ^ 7 * v132842 D b 2 3 = b 2 * b 0 ^ 7 * v132842 D b 0 1 + v641011 b * v132842 D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    linear_combination hd
  constructor
  · unfold v132842 v641011; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold v132842 v641011; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma w105599 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b)
    (he : e721402 w b < 1) : o153732 D w b ≤ max (w153357 D w b) (e721402 w b * f670928 D w b) := by
  have hn : n746359 w b ≠ 0 := w092623 w b hs.ne
  have w143865 : 0 < n746359 w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (v132842 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := w931963 w b hn
  have hpn : w (v132842 D b 0 1) = w153357 D w b * n746359 w b ^ 2 := by
    unfold w153357; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have w103511 : e721402 w b * n746359 w b = max (w (b 0)) (w (b 1)) := by
    unfold e721402; rw [div_mul_cancel₀ _ hn]
  have w147913 : max (w (b 0)) (w (b 1)) < n746359 w b := by
    have := he; unfold e721402 at this; rwa [div_lt_one₀ w143865] at this
  have hbe : w (v641011 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (v641011 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := n746359 w b with w955801
  set M := max (w153357 D w b) (e721402 w b * f670928 D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) w147913
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) w147913
  have h2 : w (b 2) = n := le_antisymm (w256299 w b 2) (not_lt.mp fun h =>
    v395425 w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (w256299 w b 3) (not_lt.mp fun h =>
    v395425 w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (v132842 D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w147913.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (v132842 D b 0 1)) (t ^ 8 * y) →
      y ≤ f670928 D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (v132842 D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (f670928 D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (e721402 w b * n) * (f670928 D w b * n ^ 2) := by
          rw [w103511, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((e721402 w b * f670928 D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro w918091
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, w918091, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have w846707 : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := w589567 (D := D) b hs.eq
  have w172231 : w (v132842 D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ w846707
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have w802162 : t = w (b 0) := max_eq_left h
      apply key _ (w (v132842 D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (v132842 D b 2 3) = w (b 0 * b 2 ^ 7 * v132842 D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, w802162]
        _ = w (b 3 * b 1 ^ 7 * v132842 D b 0 1 + v641011 b * v132842 D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * v132842 D b 0 1)) (w (v641011 b * v132842 D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have w802162 : t = w (b 1) := max_eq_right h
      apply key _ (w (v132842 D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (v132842 D b 2 3) = w (b 1 * b 3 ^ 7 * v132842 D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, w802162]
        _ = w (b 2 * b 0 ^ 7 * v132842 D b 0 1 + v641011 b * v132842 D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * v132842 D b 0 1)) (w (v641011 b * v132842 D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold o153732
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 w172231

lemma w383646 {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) : o097893 w b ≤ e721402 w b ^ 8 := by
  unfold o097893 e721402
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (v641011 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma w528052 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    p531163 D w b ≤ (e721402 w b * f670928 D w b) ^ 4 := by
  unfold p531163
  set E := e721402 w b
  set P := f670928 D w b
  set N := o097893 w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := w383646 w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem w675388 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → v090508 2 w δ → w897359 D c →
      w022940 D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (w163276 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (w076856 : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (hp : ¬ w153357 D S.w579066 (v157470 a (algebraMap K F z) q) < e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  have hs : w897359 D (v157470 a (algebraMap K F z) q) := (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have hn : n746359 S.w579066 a ≠ 0 := w092623 _ a ha.ne
  have hnc : n746359 S.w579066 (v157470 a (algebraMap K F z) q) ≠ 0 := w092623 _ _ hs.ne
  have hxd : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) =
      w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) :=
    ((w436837 K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ ha q).2 w528665).1
  have w796217 : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 := ⟨q, w076856⟩
  have hch : w796217.choose = q := w820625 S.w579066 a _ hζ ha.eq hn _ _ w796217.choose_spec w076856
  have hx0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
      max (w153357 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 a)
        (w544947 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold w486531; rw [dif_neg w221876, dif_pos w796217, hch]
  have w426862 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 := w267910 (by
    rw [w450044 _ _ H, map_one]; simpa using w043259 (w273163 _ w512847 _) w208260 w076856)
  have w833932 := w528665
  unfold w022940 at w833932
  rw [if_pos w426862] at w833932
  obtain ⟨r1, r2⟩ := w833932
  set c := v157470 a (algebraMap K F z) q with w839225
  set E := e721402 S.w579066 c with w730890
  set P := f670928 D S.w579066 c with w799076
  have w899172 : Z (E * P) := w915578 (w273163 _ w512847 _) (w350174 _ w512847 _)
  have hP : f670928 D S.w579066 a = P := (w738102 S.w579066 a _ hζ hD q).symm
  have hpn : w153357 D S.w579066 c = E * P := by
    refine le_antisymm (w753111 (w150183 _ w512847 _) w899172 ?_) (not_lt.mp hp)
    have := w139381 r1.le
    rwa [w367962 _ _ H, map_mul, w450044 _ _ H, w328919 _ _ H, ← map_mul] at this
  have hm : w544947 D S.w579066 S.δ0 c 2 ≤ E * P := by
    have w424745 : w544947 D S.w579066 (S.δ d) c 2 ≤ E * P := by
      refine w753111 (w776717 _ w512847 _ _ _) w899172 ?_
      have := w139381 r2.le
      rwa [w862363 _ _ H, map_mul, w450044 _ _ H, w328919 _ _ H, ← map_mul] at this
    have := w069002 S.w579066 (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le w424745 (mul_le_of_le_one_left zero_le (w104598 _ h2).le))
  have hN : o153732 D S.w579066 c = E * P := by
    refine le_antisymm ?_ (hpn ▸ w351379 _ _)
    have := w105599 S.w579066 c hs w076856
    rwa [hpn, max_self] at this
  have w400209 : E ≤ 1 := w940904 _ _
  have w203611 : E * P ≤ P := mul_le_of_le_one_left zero_le w400209
  set T := (o153732 D S.w579066 c * P) ^ 2 with hT
  have w966046 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc w544947 D S.w579066 S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl w203611
  have w131409 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl w203611) 2
  have hpos : p531163 D S.w579066 c ≤ T := le_trans (w528052 S.w579066 c hnc) w131409
  have hA : L (max ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) (p531163 D (S.w d) c)) = L T := by
    rw [w232752, map_pow, map_mul, w761205 _ _ H, w328919 _ _ H, w082239 _ _ H, ← map_mul, ← map_pow,
      ← w232752, max_eq_left hpos]
  rw [hxd, w966046]
  apply w550145
  unfold w211410
  split_ifs with w168031
  · have hb := hB (S.w d) (S.δ d) c w682118 (S.ap d) hs w528665 w426862 w168031
    have hb' : L (S.w d (w163276 D (S.δ d) c) ^ 2) ≤ L T := by
      have := w139381 hb
      have w033666 : L ((e721402 (S.w d) c * f670928 D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, w450044 _ _ H, w328919 _ _ H]
      rw [w232752, hA, w033666, ← w232752, max_eq_left w131409] at this
      exact this
    rw [w232752, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma w971122 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma w539549 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * v132842 D a 2 3 = a 1 ^ 7 * v132842 D a 3 1 - a 0 ^ 7 * v132842 D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have w376869 := w971122 (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' w376869
    · exact h'
  unfold v132842
  linear_combination a 3 * hD - D (a 3) * ha

lemma w989144 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma w908228 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma w918837 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := w908228 w δ hm h2 x (δ x) (by simp)
  have h3 := w908228 w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := w908228 w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma w342307 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma w172491 {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma w187385 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : n746359 w a ≠ 0) (hem : e721402 w a < 1) :
    w (a 0) < n746359 w a ∧ w (a 1) < n746359 w a ∧ w (a 2) = n746359 w a ∧ w (a 3) = n746359 w a := by
  have w254759 : max (w (a 0)) (w (a 1)) < n746359 w a := by
    unfold e721402 at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) w254759
  have h1 := lt_of_le_of_lt (le_max_right _ _) w254759
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact v395425 w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (w256299 w a 2) h)
  · by_contra h
    exact v395425 w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (w256299 w a 3) h)

lemma w698032 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : o097893 w a < e721402 w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold o097893 e721402
  rw [div_pow]
  congr 1
  unfold v641011
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma w626291 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (v132842 D a j i) = w (v132842 D a i j) := by
  rw [show v132842 D a j i = -v132842 D a i j by unfold v132842; ring, Valuation.map_neg]

lemma w033830 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : n746359 w a ≠ 0)
    (w254759 : w (a 0) = w (a 1)) (hm : w (a 1) < n746359 w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = n746359 w a) (h3 : w (a 3) = n746359 w a)
    (hp : w (v132842 D a 0 1) * n746359 w a < w (a 1) * (f670928 D w a * n746359 w a ^ 2)) :
    w (v132842 D a 3 1) = f670928 D w a * n746359 w a ^ 2 := by
  set N := n746359 w a with hN
  set m := w (a 1) with w358442
  set P := f670928 D w a * N ^ 2 with w799076
  have w291740 : 0 < N := zero_lt_iff.mpr hn
  have w704251 : ∀ i j, w (v132842 D a i j) ≤ P := fun i j => w931963 w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra w713276
  have w734712 : w (v132842 D a 3 1) < P := lt_of_le_of_ne (w704251 3 1) w713276
  have w392777 : w (v132842 D a 1 3) < P := by rw [w626291]; exact w734712
  have w506225 : w (v132842 D a 0 1) < P := by
    refine w172491 (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have w690897 : w (v132842 D a 0 3) < P := by
    have e : a 1 * v132842 D a 0 3 = -(a 0 * v132842 D a 3 1 + a 3 * v132842 D a 1 0) := by unfold v132842; ring
    have hb : w (a 1 * v132842 D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, w254759]; exact mul_lt_mul_of_pos_left w734712 hm0
      · rw [map_mul, h3, w626291, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have w881285 : w (v132842 D a 2 3) < P := by
    have e := w539549 D a ha
    have hb : w (a 2 ^ 7 * v132842 D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left w734712 (pow_pos hm0 7)
      · rw [map_mul, map_pow, w254759, w626291]
        exact mul_lt_mul_of_pos_left w690897 (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (v132842 D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have w531290 : w (v132842 D a 0 2) < P := by
    have e : a 3 * v132842 D a 0 2 = -(a 0 * v132842 D a 2 3 + a 2 * v132842 D a 3 0) := by unfold v132842; ring
    have hb : w (a 3 * v132842 D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, w254759]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left w881285 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, w626291]; exact mul_lt_mul_of_pos_left w690897 w291740
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have w885901 : w (v132842 D a 1 2) < P := by
    have e : a 3 * v132842 D a 1 2 = -(a 1 * v132842 D a 2 3 + a 2 * v132842 D a 3 1) := by unfold v132842; ring
    have hb : w (a 3 * v132842 D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left w881285 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left w734712 w291740
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have w264725 : ∀ q : Fin 4 × Fin 4, w (v132842 D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [v132842]; exact hPp)
      | exact w506225 | exact w531290 | exact w690897 | exact w885901 | exact w392777 | exact w881285
      | (rw [w626291]; exact w506225) | (rw [w626291]; exact w531290)
      | (rw [w626291]; exact w690897) | (rw [w626291]; exact w885901)
      | (rw [w626291]; exact w392777) | (rw [w626291]; exact w881285)
  have hsup : f670928 D w a * N ^ 2 < P := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => w264725 q
  exact lt_irrefl _ hsup

lemma w388413 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : v641011 a / a 3 ^ 8 = b ^ 8 * G) (w736210 : G ≠ 0) (w427169 : D b ≠ 0)
    (w618899 : v132842 D a 3 1 = D b * a 3 ^ 2) (w279899 : (2 : F) ≠ 0) :
    w163276 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have w729057 : v641011 a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold w163276 lam symbol
  rw [hg, ← hb, w729057, w618899]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = w381785 at w427169 ⊢
  subst hb
  field_simp

lemma w022648 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma w210916 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (w831082 : v667774) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D a) (hem : e721402 w a < 1)
    (hpn : w153357 D w a < e721402 w a * f670928 D w a) (hmn : e721402 w a * f670928 D w a ≤ w544947 D w δ a 2)
    (hnb : o097893 w a < e721402 w a ^ 8) :
    (e721402 w a * f670928 D w a) ^ 2 ≤ w (w163276 D δ a) := by
  have hn : n746359 w a ≠ 0 := w092623 w a hs.ne
  obtain ⟨-, h1l, hN2, w360284⟩ := w187385 w a hs.eq hn hem
  have w254759 := w698032 w a hnb
  have w713276 : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 1))
  have w739633 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (w022648 (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr w739633
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, w070265⟩ : ∃ N, N = n746359 w a := ⟨_, rfl⟩
  obtain ⟨m, w424745⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← w070265] at hn hN2 w360284 h1l
  rw [← w424745] at w254759 hm0 h1l
  have w291740 : 0 < N := zero_lt_iff.mpr hn
  have w128328 : e721402 w a = m / N := by unfold e721402; rw [w254759, ← w424745, max_self, w070265]
  have w694113 : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (v132842 D a 0 1) * N < m * (f670928 D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos w291740 3)
    unfold w153357 at this
    rw [w128328, ← w070265] at this
    calc w (v132842 D a 0 1) * N = w (v132842 D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [w694113, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * f670928 D w a * N ^ 3 := this
      _ = m * (f670928 D w a * N ^ 2) := by
          rw [w694113, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have w340903 : w (v132842 D a 3 1) = f670928 D w a * N ^ 2 := by
    subst w070265 w424745; exact w033830 D w a hs.eq hn w254759 h1l hm0 hN2 w360284 hp
  obtain ⟨P, w513159⟩ : ∃ P, P = f670928 D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← w513159] at hp w340903
  have w371983 : f670928 D w a ≠ 0 := w532916 w a hs
  have hPp : 0 < P := by
    rw [w513159]; exact zero_lt_iff.mpr (mul_ne_zero w371983 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (v015178 D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold w544947 m768693 at this
    rw [w128328, ← w070265, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * f670928 D w a * N ^ 3 := by
          rw [w513159, w694113, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have w088162 : w A = 1 := by rw [hA, Valuation.map_div, w254759, ← w424745, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← w424745, w360284]
  have w246726 : e721402 w a = w b := by rw [w128328, hbw]
  have w369194 : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have w055743 : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at w369194; exact hm0.ne' w369194.symm
  have hbe : v641011 a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold v641011; have := w713276 1; field_simp
  have w736210 : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold v641011 at this; exact sub_eq_zero.mp this
  have w713233 : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos w291740 8)
    unfold o097893 at this
    rw [w128328, ← w070265, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← w424745] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have w848249 : w (A ^ 4 - 1) < 1 := w989144 w h2 (A ^ 4) (by rw [← pow_mul]; exact w713233)
  have hA2 : w (A ^ 2 - 1) < 1 := w989144 w h2 (A ^ 2) (by rw [← pow_mul]; exact w848249)
  have hA1 : w (A - 1) < 1 := w989144 w h2 A hA2
  have hR := (w831082 K F w δ h2 hap).2 A hA1
  have w763129 : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ w713233))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have w826361 : D b = v132842 D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold v132842; simp only [smul_eq_mul]
    have := w713276 3; field_simp
  have hDA : D A = v132842 D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold v132842; simp only [smul_eq_mul]
    have := w713276 1; field_simp
  have w347625 : w (D b) = f670928 D w a := by
    rw [w826361, Valuation.map_div, map_pow, w360284, w340903, w513159,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have w427169 : D b ≠ 0 := fun h => w371983 (by rw [← w347625, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := w713276 1; field_simp
    rwa [e, w088162, one_mul, ← w424745] at this
  have w681963 : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := w713276 3; field_simp
    rwa [e, w360284, w369194] at this
  have w774279 : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * v015178 D a (δ ∘ a) 2) +
      (a 3 * v132842 D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * v132842 D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [w128528, w826361, hDA]
    simp only [Function.comp_apply]
    have h1 := w713276 1; have h3 := w713276 3
    subst hA hb; unfold v132842; field_simp; ring
  have w911476 : w (v015178 D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have w512847 : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (v015178 D a (δ ∘ a) 2) := by
    have h := congrArg w w774279
    rw [map_mul, map_mul, map_pow, map_pow, w360284, ← w424745] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← w424745]
    rw [Valuation.map_neg, map_mul, ← w424745]
    have hE : m * P * (w 2 * m) < m * w (v015178 D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (v015178 D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (v015178 D a (δ ∘ a) 2)) := by rw [w078352]; ac_rfl
        _ < m * w (v015178 D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr w911476)) (w104598 w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, w360284, w626291 D w a 0 1]
      calc N * w (v132842 D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (v132842 D a 0 1) * (w 2 * m) := mul_le_mul_right w681963 _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← w424745, w340903]
      exact mul_le_mul_right he _

  have w536993 : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have w620991 : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have w279899 : (2 : F) ≠ 0 := w022648 (K := K)
    rw [w536993]; field_simp; ring
  have hk : w 2 * f670928 D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine w342307 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * f670928 D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [w513159, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (v015178 D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [w512847, w078352]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have w886714 : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, w088162, one_pow, mul_one, w347625,
      le_div_iff₀ (zero_lt_iff.mpr w371983)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [w620991, Valuation.map_add_eq_of_lt_left]
    · exact w886714
    · refine lt_of_lt_of_le ?_ w886714
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt w848249 w763129))
  have w683248 := w918837 w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have w105040 : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have w289734 : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [w105040]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [w289734, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr w055743) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx w713233 :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right w683248 _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : v641011 a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := w713276 3; field_simp
  have w467330 := w388413 D δ a b (A ^ 8 - 1) hb (w713276 1) (w713276 3) hg w736210 w427169
    (by rw [w826361]; have := w713276 3; field_simp) (w022648 (K := K))
  have hw := congrArg w w467330
  simp only [map_mul, map_pow] at hw
  rw [w360284, w347625, ← w424745] at hw
  rw [w246726]
  refine w342307 (mul_ne_zero w739633 (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * f670928 D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * f670928 D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← w369194, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma w218622 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : w897359 D a)
    (hem : e721402 w a < 1) : o153732 D w a ≤ max (w153357 D w a) (e721402 w a ^ 7 * f670928 D w a) := by
  have hn := w092623 w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := w187385 w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ e721402 w a * n746359 w a := by
    intro i hi; unfold e721402; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (v132842 D a 2 3) ≤ e721402 w a ^ 7 * f670928 D w a * n746359 w a ^ 2 := by
    have e := w539549 D a hs.eq
    have hb : w (a 2 ^ 7 * v132842 D a 2 3) ≤ (e721402 w a * n746359 w a) ^ 7 * (f670928 D w a * n746359 w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (w931963 w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply w342307 (pow_ne_zero 7 hn)
    calc w (v132842 D a 2 3) * n746359 w a ^ 7 = n746359 w a ^ 7 * w (v132842 D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold o153732 w153357
  exact w219388 (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma w007016 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    o097893 w a ≤ e721402 w a ^ 8 := by
  unfold o097893 e721402; rw [div_pow]
  apply w735757
  unfold v641011
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma w329079 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : p531163 D w a ≤ (e721402 w a * f670928 D w a) ^ 4 := by
  have hnb := w007016 w a
  unfold p531163
  by_cases hY : e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc f670928 D w a ^ 4 * o097893 w a ^ 2
      ≤ f670928 D w a ^ 4 * (e721402 w a ^ 8 * max (o097893 w a) (w 4 * e721402 w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (e721402 w a * f670928 D w a) ^ 4 * (e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8)) := by
        rw [mul_pow, show e721402 w a ^ 8 = e721402 w a ^ 4 * e721402 w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma w577709 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : e721402 w a ≠ 0)
    (ht : o097893 w a = e721402 w a ^ 8) : p531163 D w a = (e721402 w a * f670928 D w a) ^ 4 := by
  unfold p531163
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (e721402 w a ^ 4), mul_assoc, ← pow_add]

lemma w215471 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, v157470 a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩

lemma w308143 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := w215471 a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact w056270 w ζ hζ
  have w575570 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have w618899 : ∀ i j, w (v132842 D (v157470 a ζ q) i j) = w (v132842 D a (π i) (π j)) := by
    intro i j
    have e : v132842 D (v157470 a ζ q) i j = u i * u j * v132842 D a (π i) (π j) := by
      unfold v132842; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, w575570 i, w575570 j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold f670928; rw [w573578 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [w618899]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (v132842 D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (v132842 D a r.1 r.2) = w (v132842 D (v157470 a ζ q) i j) := by rw [w618899, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (v132842 D (v157470 a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma w298599 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (w043259 hy hx (not_le.mp h')))

lemma w785673 {F : Type} [Field F] (w579066 w' : Valuation F Γ) (w512847 : ∀ g, Z (w579066 g))
    (H : ∀ g, L (w' g) = L (w579066 g)) (δ : F → F) (hap : v090508 2 w' δ) : v090508 2 w579066 δ where
  add g h := w298599 (w512847 _) (w915578 (w512847 _) (w655124 (w512847 _) (w512847 _))) (by
    have := w139381 (hap.add g h); simp only [map_mul, w232752, H] at this
    simpa only [map_mul, w232752] using this)
  mul g h := w298599 (w512847 _) (w915578 (w512847 _) (w915578 (w512847 _) (w512847 _))) (by
    have := w139381 (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := w298599 (w512847 _) (w915578 (w512847 _) (w512847 _)) (by
    have := w139381 hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem w987720 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → v090508 2 w δ → w897359 D c →
      w022940 D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (w163276 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (w076856 : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (hp : w153357 D S.w579066 (v157470 a (algebraMap K F z) q) < e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, w052822⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← w052822] at w221876 w528665 w076856 hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [w052822, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [w052822]; exact D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have w890153 : w897359 D (v157470 a ζ q) := (w436837 K F D S.w579066 S.δ0 a ζ h2 S.w121116 hζ ha q).1
  have hxd : w486531 D (S.w d) (S.δ d) a ζ = w211410 D (S.w d) (S.δ d) (v157470 a ζ q) :=
    ((w436837 K F D (S.w d) (S.δ d) a ζ w682118 (S.ap d) hζ ha q).2 w528665).1
  have w796217 : ∃ q', e721402 S.w579066 (v157470 a ζ q') < 1 := ⟨q, w076856⟩
  have hx0 : w486531 D S.w579066 S.δ0 a ζ =
      max (w153357 D S.w579066 (v157470 a ζ q) * f670928 D S.w579066 a) (w544947 D S.w579066 S.δ0 (v157470 a ζ q) 2 ^ 2) ^ 2 := by
    unfold w486531
    rw [dif_neg w221876, dif_pos w796217,
      w820625 S.w579066 a ζ hζ ha.eq (w092623 _ a ha.ne) _ _ w796217.choose_spec w076856]
  have w809942 : ¬ w022940 D S.w579066 S.δ0 (v157470 a ζ q) := fun h => w221876 ⟨q, h⟩
  rw [hxd, hx0, ← w308143 D S.w579066 a ζ hζ hD q]
  generalize v157470 a ζ q = c at w890153 w528665 w076856 hp w809942 ⊢
  have w143865 : n746359 S.w579066 c ≠ 0 := w092623 _ c w890153.ne
  have w131353 : e721402 (S.w d) c < 1 := w267910 (by
    rw [w450044 _ _ H, map_one]; simpa using w043259 (w273163 _ w512847 _) w208260 w076856)
  have w304012 : e721402 S.w579066 c ≠ 0 := by
    unfold e721402
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) w143865
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w890153.ne 0))
  have w371983 : f670928 D S.w579066 c ≠ 0 := w532916 _ c w890153
  have hee : 0 < e721402 S.w579066 c * f670928 D S.w579066 c := zero_lt_iff.mpr (mul_ne_zero w304012 w371983)
  have w376869 := w104598 S.w579066 h2
  have hmn0 : e721402 S.w579066 c * f670928 D S.w579066 c ≤ w544947 D S.w579066 S.δ0 c 2 := by
    have := w809942; unfold w022940 at this; rw [if_pos w076856, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := w069002 S.w579066 S.δ0 (S.δ d) φ hc c w143865
  have e2 := w069002 S.w579066 (S.δ d) S.δ0 (-φ) hc' c w143865
  rw [max_eq_left hp.le] at e1 e2
  have w758586 : w544947 D S.w579066 (S.δ d) c 2 ≤ e721402 S.w579066 c * f670928 D S.w579066 c := by
    have hr := w528665; unfold w022940 at hr; rw [if_pos w131353] at hr
    apply w298599 (w776717 _ w512847 _ _ _) (w915578 (w273163 _ w512847 _) (w350174 _ w512847 _))
    have := w139381 hr.2.le
    rwa [w862363 _ _ H, map_mul, w450044 _ _ H, w328919 _ _ H, ← map_mul] at this
  have w537513 : w544947 D S.w579066 S.δ0 c 2 = e721402 S.w579066 c * f670928 D S.w579066 c :=
    le_antisymm (le_trans e2 (max_le w758586 (mul_le_of_le_one_left zero_le w376869.le))) hmn0
  have hmn' : e721402 S.w579066 c * f670928 D S.w579066 c ≤ w544947 D S.w579066 (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee w376869)) (lt_irrefl _)
  rw [w537513]
  apply w550145
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.w579066 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := w218622 D S.w579066 c w890153 w076856
  have hpos := w329079 D S.w579066 c
  have w247349 : Z (p531163 D S.w579066 c) :=
    w983635 (w915578 (w467754 (w350174 _ w512847 _) 4) (w467754 (w075211 _ w512847 _) 2))
      (w915578 (w467754 (w273163 _ w512847 _) 4) (w655124 (w075211 _ w512847 _) (w915578 (w512847 4) (w467754 (w273163 _ w512847 _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (w153357 D S.w579066 c * f670928 D S.w579066 c) ((e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have w285993 : (o153732 D S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc e721402 S.w579066 c ^ 7 * f670928 D S.w579066 c * f670928 D S.w579066 c
          = e721402 S.w579066 c ^ 5 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 := by
            rw [mul_pow, show e721402 S.w579066 c ^ 7 = e721402 S.w579066 c ^ 5 * e721402 S.w579066 c ^ 2 by rw [← pow_add],
              sq (f670928 D S.w579066 c)]
            simp only [mul_assoc]
        _ ≤ 1 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (w940904 _ _)) _
        _ = _ := one_mul _
  have w127345 : (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have w624085 : (w153357 D S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ (o153732 D S.w579066 c * f670928 D S.w579066 c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (w351379 _ _) _) 2
  have hX2 : X ^ 2 = max ((w153357 D S.w579066 c * f670928 D S.w579066 c) ^ 2) ((e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have w821102 : o097893 S.w579066 c < e721402 S.w579066 c ^ 8 → o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := fun h =>
    w267910 (by
      rw [w991703 _ _ H, map_pow, w450044 _ _ H, ← map_pow]
      exact w043259 (w075211 _ w512847 _) (w467754 (w273163 _ w512847 _) 8) h)
  have w667275 : ¬ o097893 S.w579066 c < e721402 S.w579066 c ^ 8 → p531163 D S.w579066 c = (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4 :=
    fun h => w577709 D S.w579066 c h4 w304012
      (le_antisymm (w007016 _ _) (not_lt.mp h))
  unfold w211410
  by_cases w168031 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8
  · rw [if_pos w168031]
    have hL : L (max (max ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) (p531163 D (S.w d) c))
        (S.w d (w163276 D (S.δ d) c) ^ 2)) = L (max (max ((o153732 D S.w579066 c * f670928 D S.w579066 c) ^ 2)
          (p531163 D S.w579066 c)) (S.w579066 (w163276 D (S.δ d) c) ^ 2)) := by
      simp only [w232752, map_pow, map_mul, w761205 _ _ H, w328919 _ _ H, w082239 _ _ H, H]
    rw [hL]
    congr 1
    have w974735 : S.w579066 (w163276 D (S.δ d) c) ^ 2 ≤
        max (max ((o153732 D S.w579066 c * f670928 D S.w579066 c) ^ 2) (p531163 D S.w579066 c))
          ((e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c w682118 (S.ap d) w890153 w528665 w131353 w168031
      apply w298599 (w467754 (w512847 _) 2) (w655124 (w655124 (w467754 (w915578 (w822603 _ w512847 _)
        (w350174 _ w512847 _)) 2) w247349) (w467754 (w915578 (w273163 _ w512847 _) (w350174 _ w512847 _)) 4))
      have := w139381 hb
      simp only [w232752, map_pow, map_mul, w761205 _ _ H, w328919 _ _ H, w082239 _ _ H, w450044 _ _ H,
        H] at this
      simpa only [w232752, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le w285993 (hpos.trans w127345))
        (w974735.trans (max_le (max_le w285993 (hpos.trans w127345)) w127345))
    · rw [hX2]
      refine max_le (w624085.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases w942893 : o097893 S.w579066 c < e721402 S.w579066 c ^ 8
      · have w800715 := w210916 D S.w579066 (S.δ d) c w831082 h2
          (w785673 S.w579066 (S.w d) w512847 H (S.δ d) (S.ap d)) w890153 w076856 hp hmn' w942893
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le w800715 2
      · rw [← w667275 w942893]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg w168031]
    have w942893 : ¬ o097893 S.w579066 c < e721402 S.w579066 c ^ 8 := fun h => w168031 (w821102 h)
    have hL : L (max (max ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) (p531163 D (S.w d) c)) 0) =
        L (max (max ((o153732 D S.w579066 c * f670928 D S.w579066 c) ^ 2) (p531163 D S.w579066 c)) 0) := by
      simp only [w232752, map_pow, map_mul, w761205 _ _ H, w328919 _ _ H, w082239 _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, w667275 w942893]
    refine le_antisymm (max_le w285993 w127345) ?_
    rw [hX2]
    exact max_le (w624085.trans (le_max_left _ _)) (le_max_right _ _)


lemma w209542 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    f670928 D w (fun i => s i * a (π i)) = f670928 D w a := by
  have hnA : n746359 w (fun i => s i * a (π i)) = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have w618899 : ∀ i j, w (v132842 D (fun i => s i * a (π i)) i j) = w (v132842 D a (π i) (π j)) := by
    intro i j
    have e : v132842 D (fun i => s i * a (π i)) i j = s i * s j * v132842 D a (π i) (π j) := by
      simp only [v132842, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold f670928
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [w618899]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (v132842 D a q.1 q.2) = w (v132842 D (fun i => s i * a (π i)) i j) := by rw [w618899, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (v132842 D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma w967959 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ v157470 a ζ q = fun i => s i * a (π i) := by
  have h1 := w056270 w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have w110546 : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, w110546, by
      funext j; fin_cases j <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, w110546, by
      funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, w110546, by
      funext j; fin_cases j <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, w110546, by
      funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩

lemma w440877 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := w967959 (D := D) w a ζ hζ hD q
  rw [e]; exact w209542 w a s π hπ hs hDs

lemma w762006 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := w056270 w ζ hζ
  have w081924 := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at w081924 hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have w918407 : w (δ (-1)) ≤ w 2 := by
    have := w081924 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have w376869 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le w918407 (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, w078352] at w376869
  by_cases w739633 : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, w739633, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self w739633, le_div_iff₀ (zero_lt_iff.mpr w739633)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := w376869

lemma w567121 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := w056270 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (w762006 w δ hap ζ hζ)

lemma w420844 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    m768693 D δ (w002935 ζ 1 a) k = m768693 D δ a (![0, 2, 1, 3] k) ∨
      m768693 D δ (w002935 ζ 1 a) k = -m768693 D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]; ring
  · left; simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]
  · left; simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]
  · right; simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]; ring

lemma w823609 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    m768693 D δ (w002935 ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * m768693 D δ a (![0, 3, 2, 1] k) +
      4 * v015178 D (w002935 ζ 2 a) (fun j => δ (w002935 ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma w625656 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0) :
    w874362 D w δ a ≤ max (w874362 D w δ (w002935 ζ 2 a)) (f670928 D w a) := by
  have h1 := w056270 w ζ hζ
  have hch : w002935 ζ 2 a = v157470 a ζ (2, false) := by simp [v157470, v992182]
  have hnc : n746359 w (w002935 ζ 2 a) = n746359 w a := by rw [hch]; exact w573578 w a ζ hζ _
  have hep : f670928 D w (w002935 ζ 2 a) = f670928 D w a := by rw [hch]; exact w440877 w a ζ hζ hD _
  have w947800 : n746359 w (w002935 ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (w002935 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ n746359 w a := by
    intro j
    fin_cases j
    · simp [w002935]
    · simp only [w002935]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (w567121 w δ h2 hap ζ hζ _) (w256299 w a 3)
    · simp [w002935]
    · simp only [w002935]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (w567121 w δ h2 hap ζ hζ _) (w256299 w a 1)
  have hM : ∀ k, w (4 * v015178 D (w002935 ζ 2 a) (fun j => δ (w002935 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ f670928 D w a * n746359 w a ^ 3 := by
    intro k
    set E := fun j => δ (w002935 ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * v132842 D (w002935 ζ 2 a) i l) ≤ f670928 D w a * n746359 w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ n746359 w a * (f670928 D w (w002935 ζ 2 a) * n746359 w (w002935 ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (w931963 w _ w947800 i l)
        _ = f670928 D w a * n746359 w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [w050499]
    have e : 4 * (E (k.succAbove 0) * v132842 D (w002935 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * v132842 D (w002935 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * v132842 D (w002935 ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * v132842 D (w002935 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * v132842 D (w002935 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * v132842 D (w002935 ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, w544947 D w δ a (![0, 3, 2, 1] k) ≤ max (w544947 D w δ (w002935 ζ 2 a) k) (f670928 D w a) := by
    intro k
    unfold w544947
    rw [hnc]
    apply w219388 (pow_ne_zero 3 hn)
    have e := w823609 (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * m768693 D δ a (![0, 3, 2, 1] k) =
        m768693 D δ (w002935 ζ 2 a) k - 4 * v015178 D (w002935 ζ 2 a) (fun j => δ (w002935 ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (m768693 D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * m768693 D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (w136788 w δ _ _) le_rfl)

lemma w856143 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool) :
    w874362 D w δ a ≤ max (w874362 D w δ (v157470 a ζ q)) (f670928 D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : w874362 D w δ (v157470 a ζ (i, s)) = w874362 D w δ (w002935 ζ i a) := by
    cases s
    · simp [v157470, v992182]
    · simp only [v157470, v992182, if_true]; exact w951174 w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [w002935]))
  · change w874362 D w δ a ≤ max (w874362 D w δ (w002935 ζ 1 a)) (f670928 D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : n746359 w (w002935 ζ 1 a) = n746359 w a := by
      have : w002935 ζ 1 a = v157470 a ζ (1, false) := by simp [v157470, v992182]
      rw [this]; exact w573578 w a ζ hζ _
    have hk : ∀ k, w544947 D w δ (w002935 ζ 1 a) k = w544947 D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold w544947
      rw [hnc]
      rcases w420844 (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold w874362
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact w136788 w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact w136788 w δ _ _
  · exact w625656 w δ h2 hap a ζ hζ hD hn

lemma w154591 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * v015178 D c e 2 + c 2 ^ 7 * v015178 D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * v132842 D c 1 3 ∧
      c 1 ^ 7 * v015178 D c e 2 + c 2 ^ 7 * v015178 D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * v132842 D c 0 3 ∧
      c 3 ^ 7 * v015178 D c e 2 - c 2 ^ 7 * v015178 D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * v132842 D c 0 1 := by
  simp only [v015178, Matrix.det_fin_three, v132842]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma w804989 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ n746359 w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (w256299 w c i) n

lemma w359779 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : n746359 w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < n746359 w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < n746359 w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ n746359 w c ^ 4 :=
    Valuation.map_sub_le _ (w804989 w c i 4) (w804989 w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < n746359 w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * n746359 w c ^ 4 := mul_le_mul_right (w804989 w c j 4) _
      _ < 1 * n746359 w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = n746359 w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma w496141 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w831082 : v667774) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : n746359 w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ n746359 w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < n746359 w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (w831082 K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set w005260 := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : w005260 ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + w005260 * c 3 ^ 4 := by
    simp only [w005260]; linear_combination (-1 / 2 : F) * hc
  have hS : w005260 = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [w005260]; ring
  have w376869 : 0 < n746359 w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + w005260 ^ 2 / 2) < n746359 w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 w376869) (one_mul _))
  have hT : w T ≤ max (w (T + w005260 ^ 2 / 2)) (w (w005260 ^ 2 / 2)) := by
    calc w T = w ((T + w005260 ^ 2 / 2) - w005260 ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have w182631 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => w804989 w c i 4
  have w497299 : n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ n746359 w c ^ 4 → w y ≤ n746359 w c ^ 4 →
      w (x * y + w005260 * c 3 ^ 4) ≤ max (w x) (w w005260) * n746359 w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (w182631 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := Valuation.map_sub_le _ (w182631 0) (w182631 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := Valuation.map_sub_le _ (w182631 0) (w182631 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ n746359 w c ^ 4 := Valuation.map_sub_le _ (w182631 2) (w182631 3)
  have w224482 : w w005260 ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, w497299]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans w224482 (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := w359779 w h2 c hn 0 1 hb
    have w079641 := w359779 w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, w497299]
    have h4 : 0 < n746359 w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt w224482 (max_lt l1 w079641))) h4)

lemma w754114 {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma w261245 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (w831082 : v667774) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c)
    (w009678 : w (c 2) = n746359 w c)
    (hlt : f670928 D w c < w874362 D w δ c ∨ (o097893 w c < 1 ∧ f670928 D w c ≤ w874362 D w δ c)) :
    w874362 D w δ c ≤ w544947 D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : n746359 w c ≠ 0 := w092623 w c hs.ne
  have w721042 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have w315701 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    linear_combination e
  have hI := w154591 (D := D) c (δ ∘ c) w721042 w315701
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with w954161
  have hF := w496141 (K := K) w831082 w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 0 = T * v132842 D c 1 3 := by
    simp only [m768693, w954161]; linear_combination 4 * hI.1
  have w674330 : c 1 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 1 = T * v132842 D c 0 3 := by
    simp only [m768693, w954161]; linear_combination 4 * hI.2.1
  have w514551 : c 3 ^ 7 * m768693 D δ c 2 - c 2 ^ 7 * m768693 D δ c 3 = T * v132842 D c 0 1 := by
    simp only [m768693, w954161]; linear_combination 4 * hI.2.2
  obtain ⟨w450000, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (w544947 D w δ c)
  have hjm : w874362 D w δ c = w544947 D w δ c w450000 := hk
  by_contra w501449
  rw [not_le] at w501449
  have h3 : 0 < n746359 w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < n746359 w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have w754179 : 0 < n746359 w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (m768693 D δ c k) = w544947 D w δ c k * n746359 w c ^ 3 := fun k => by
    unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have w507373 : ∀ x : Γ, n746359 w c ^ 7 * (x * n746359 w c ^ 3) = x * n746359 w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have w705878 : ∀ x : Γ, n746359 w c ^ 8 * (x * n746359 w c ^ 2) = x * n746359 w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * v132842 D c i j) < w874362 D w δ c * n746359 w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := w931963 (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (v132842 D c i j) ≤ n746359 w c ^ 8 * (f670928 D w c * n746359 w c ^ 2) := mul_le_mul' hF.1 hp
        _ = f670928 D w c * n746359 w c ^ 10 := w705878 _
        _ < w874362 D w δ c * n746359 w c ^ 10 := mul_lt_mul_of_pos_right hA w754179
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := by
        unfold o097893 v641011 at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < f670928 D w c * n746359 w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (w532916 w c hs) (pow_ne_zero _ hn))
      calc w T * w (v132842 D c i j) ≤ w T * (f670928 D w c * n746359 w c ^ 2) := mul_le_mul_right hp _
        _ < n746359 w c ^ 8 * (f670928 D w c * n746359 w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = f670928 D w c * n746359 w c ^ 10 := w705878 _
        _ ≤ w874362 D w δ c * n746359 w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * m768693 D δ c 2) < w874362 D w δ c * n746359 w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (w544947 D w δ c 2 * n746359 w c ^ 3)
        ≤ n746359 w c ^ 7 * (w544947 D w δ c 2 * n746359 w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (w256299 w c k) 7) _
      _ = w544947 D w δ c 2 * n746359 w c ^ 10 := w507373 _
      _ < w874362 D w δ c * n746359 w c ^ 10 := mul_lt_mul_of_pos_right w501449 w754179
  have w951282 : w (c 2 ^ 7 * m768693 D δ c w450000) = w874362 D w δ c * n746359 w c ^ 10 := by
    rw [map_mul, map_pow, w009678, hmi, ← hjm, w507373]
  have fin : ∀ k i j, (c k ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c w450000 = T * v132842 D c i j ∨
      c k ^ 7 * m768693 D δ c 2 - c 2 ^ 7 * m768693 D δ c w450000 = T * v132842 D c i j) → False := by
    intro k i j h
    have := w754114 w _ _ _ h
    rw [w951282] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases w450000
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl w674330)
  · exact absurd hjm (ne_of_gt w501449)
  · exact fin 3 0 1 (Or.inr w514551)

lemma w979911 {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (w043259 hx hy h))
  · exact h

lemma w893942 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : o153732 D w c ≤ f670928 D w c := by
  unfold o153732 f670928
  exact w735757 (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma w813062 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : n746359 w c ≠ 0) : o097893 w c ≤ 1 := by
  unfold o097893 v641011
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ n746359 w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (w256299 w c 0) 8)
        (pow_le_pow_left₀ zero_le (w256299 w c 1) 8)

def w433353 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → w897359 D a → v667774 → Choice →
  (¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) →
  w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) →
  e721402 S.w579066 (v157470 a (algebraMap K F z) q) = 1 → e721402 S.w579066 (w023256 (v157470 a (algebraMap K F z) q)) = 1 →
  e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 →
  o097893 S.w579066 (v157470 a (algebraMap K F z) q) < 1 →
  o153732 D S.w579066 (v157470 a (algebraMap K F z) q) < f670928 D S.w579066 (v157470 a (algebraMap K F z) q) →
  w544947 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) 2 = f670928 D S.w579066 (v157470 a (algebraMap K F z) q) →
  w874362 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) = f670928 D S.w579066 (v157470 a (algebraMap K F z) q) →
  w042822 (f670928 D S.w579066 (v157470 a (algebraMap K F z) q) ^ 4) ≤
    w042822 (S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q)) ^ 2)

theorem w501056 (w390116 : w433353) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → v090508 2 w δ → w897359 D c →
      w022940 D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (w163276 D δ c) ^ 2 ≤
        max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (w076856 : ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (w426862 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) =
      w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, w897359 D (v157470 a (algebraMap K F z) q) := fun q =>
    (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have hna : n746359 S.w579066 a ≠ 0 := w092623 _ a ha.ne
  have w804005 : ∀ q', e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1 →
      e721402 (S.w d) (v157470 a (algebraMap K F z) q') < 1 := fun q' h =>
    w267910 (by rw [w450044 _ _ H, map_one]; simpa using w043259 (w273163 _ w512847 _) w208260 h)
  have w796217 : ¬ ∃ q', e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := w820625 (S.w d) a _ hζ ha.eq (w092623 _ a ha.ne) q' q (w804005 q' h') w426862
    subst e; exact w076856 h'
  have hxd : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) =
      w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) :=
    (((w436837 K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ ha) q).2 w528665).1
  have hx0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531; rw [dif_neg w221876, dif_neg w796217]
  have w967470 : e721402 S.w579066 (w023256 (v157470 a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : e721402 S.w579066 (v157470 a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [w781041]; exact lt_of_le_of_ne (w940904 _ _) hx
    have e := w820625 (S.w d) a _ hζ ha.eq (w092623 _ a ha.ne) _ q (w804005 _ hx') w426862
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := v157470 a (algebraMap K F z) q with w839225
  have w868604 : e721402 S.w579066 (w023256 c) = 1 := w967470
  have w890153 : w897359 D c := hs q
  have hnc : n746359 S.w579066 c ≠ 0 := w092623 _ c w890153.ne
  have w350611 : n746359 (S.w d) c ≠ 0 := w092623 _ c w890153.ne
  have w284416 : e721402 S.w579066 c = 1 := le_antisymm (w940904 _ _) (not_lt.mp w076856)
  have w601939 : ¬ (o097893 S.w579066 c < 1 ∧ o153732 D S.w579066 c < f670928 D S.w579066 c ∧ w874362 D S.w579066 S.δ0 c < f670928 D S.w579066 c) := by
    rintro ⟨r1, r2, w080042⟩
    apply w221876
    refine ⟨q, ?_⟩
    unfold w022940; rw [if_neg w076856]; exact ⟨w868604, r1, r2, w080042⟩
  have w833932 : w544947 D (S.w d) (S.δ d) c 2 < e721402 (S.w d) c * f670928 D (S.w d) c := by
    have := w528665; unfold w022940 at this; rw [if_pos w426862] at this; exact this.2
  have w009678 : S.w579066 (c 2) = n746359 S.w579066 c := by
    have hd : S.w d (c 2) = n746359 (S.w d) c := by
      have hlt := w426862
      unfold e721402 at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr w350611), max_lt_iff] at hlt
      by_contra w713276
      exact v395425 (S.w d) c w890153.eq w350611 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (w256299 _ c 2) w713276)
    apply w979911 (w512847 _) (w125408 _ w512847 c) (w256299 _ c 2)
    rw [← H, hd]; exact w994419 _ _ H c
  have w813682 : ∀ w : Valuation F Γ, f670928 D w c = f670928 D w a := fun w =>
    w440877 w a _ hζ hD q
  have w376869 := w104598 S.w579066 h2
  have w501620 : 0 < f670928 D S.w579066 c := zero_lt_iff.mpr (w532916 _ c w890153)
  have w740289 : S.w579066 8 * max (e721402 S.w579066 c * f670928 D S.w579066 c) (w153357 D S.w579066 c) < f670928 D S.w579066 c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (w940904 _ _))
      (le_trans (w351379 _ c) (w893942 _ c))) _) (mul_lt_of_lt_one_left w501620 w376869)
  have hmn : ∀ x, x ≤ w544947 D S.w579066 S.δ0 c 2 → f670928 D S.w579066 c ≤ x → x ≤ w544947 D S.w579066 (S.δ d) c 2 := by
    intro x hx hex
    have e := w069002 S.w579066 (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) w740289) (lt_irrefl _)
  have w568672 : L (w544947 D S.w579066 (S.δ d) c 2) ≤ L (f670928 D S.w579066 c) := by
    rw [← w862363 S.w579066 (S.w d) H, ← w328919 S.w579066 (S.w d) H]
    exact w139381 (le_trans w833932.le (mul_le_of_le_one_left zero_le (w940904 _ _)))
  have w380577 : w874362 D S.w579066 S.δ0 c ≤ f670928 D S.w579066 c := by
    by_contra hlt
    push_neg at hlt
    have hm := w261245 w831082 S.w579066 S.δ0 h2 S.w121116 c w890153 w009678 (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (f670928 D S.w579066 c) < L (w544947 D S.w579066 (S.δ d) c 2) :=
      w043259 (w350174 _ w512847 c) (w776717 _ w512847 _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd w568672 (not_le.mpr h3)
  have w112085 : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a := by
    have := w856143 S.w579066 S.δ0 h2 S.w121116 a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← w813682 S.w579066]; exact w380577
  have w654022 : o097893 S.w579066 c ≤ 1 := w813062 _ c hnc
  have w942893 : o097893 S.w579066 c ≠ 0 := by
    unfold o097893 v641011
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr w890153.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.w579066 4 ≤ 1 := by
    have w033666 : (4 : F) = 2 * 2 := by norm_num
    rw [w033666, map_mul]; exact mul_le_one' h2.le h2.le
  have w696855 : p531163 D S.w579066 c ≤ f670928 D S.w579066 c ^ 4 := by
    unfold p531163
    rw [w284416, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr w942893) (le_max_left _ _))]
    calc f670928 D S.w579066 c ^ 4 * o097893 S.w579066 c ^ 2 ≤ f670928 D S.w579066 c ^ 4 * o097893 S.w579066 c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le w654022) _
      _ ≤ f670928 D S.w579066 c ^ 4 * max (o097893 S.w579066 c) (S.w579066 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) = L (f670928 D S.w579066 c ^ 4) := by
    rw [hx0, max_eq_left w112085, w813682]
  apply w550145
  rw [hxd, hT]
  have w922698 : L ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) ≤ L (w211410 D (S.w d) (S.δ d) c) :=
    w139381 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (p531163 D (S.w d) c) ≤ L (w211410 D (S.w d) (S.δ d) c) :=
    w139381 (le_trans (le_max_right _ _) (le_max_left _ _))
  have w229907 : L (f670928 D S.w579066 c ^ 4) = L (f670928 D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, w328919 S.w579066 (S.w d) H]
  apply le_antisymm
  · have e1 : L ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) ≤ L (f670928 D S.w579066 c ^ 4) := by
      rw [w229907]; apply w139381
      calc (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ (f670928 D (S.w d) c * f670928 D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (w893942 _ c) _) 2
        _ = f670928 D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (p531163 D (S.w d) c) ≤ L (f670928 D S.w579066 c ^ 4) := by
      rw [w082239 S.w579066 (S.w d) H]; exact w139381 w696855
    have w694113 : L ((e721402 (S.w d) c * f670928 D (S.w d) c) ^ 4) ≤ L (f670928 D S.w579066 c ^ 4) := by
      rw [w229907]; apply w139381
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (w940904 _ _)) 4
    unfold w211410
    rw [w232752, w232752]
    refine max_le (max_le e1 e2) ?_
    split_ifs with w168031
    · have hb := hB (S.w d) (S.δ d) c w682118 (S.ap d) w890153 w528665 w426862 w168031
      refine le_trans (w139381 hb) ?_
      rw [w232752, w232752]; exact max_le (max_le e1 e2) w694113
    · rw [map_zero]; exact zero_le
  · by_cases hnb : o097893 S.w579066 c < 1
    · by_cases hnn : o153732 D S.w579066 c < f670928 D S.w579066 c
      · have hj : f670928 D S.w579066 c ≤ w874362 D S.w579066 S.δ0 c := by
          by_contra h; exact w601939 ⟨hnb, hnn, not_le.mp h⟩
        have w851637 : w874362 D S.w579066 S.δ0 c = f670928 D S.w579066 c := le_antisymm w380577 hj
        have hm := w261245 w831082 S.w579066 S.δ0 h2 S.w121116 c w890153 w009678 (Or.inr ⟨hnb, hj⟩)
        have w835561 : w544947 D S.w579066 S.δ0 c 2 = f670928 D S.w579066 c :=
          le_antisymm (le_trans (w136788 _ _ c 2) w380577) (le_trans hj hm)
        have w845670 := w390116 K F D S a z d q hz ha w831082 w436837 w221876 w528665 w284416 w868604 w426862 hnb hnn w835561 w851637
        have w168031 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := w267910 (by
          rw [w991703 S.w579066 (S.w d) H, map_pow, w450044 S.w579066 (S.w d) H, w284416, map_one, one_pow]
          simpa using w043259 (w075211 _ w512847 c) w208260 hnb)
        refine le_trans w845670 (w139381 ?_)
        unfold w211410; rw [if_pos w168031]; exact le_max_right _ _
      · have w264723 : o153732 D S.w579066 c = f670928 D S.w579066 c :=
          le_antisymm (w893942 _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) w922698
        rw [map_pow, map_pow, map_mul, w761205 S.w579066 (S.w d) H, w328919 S.w579066 (S.w d) H, w264723, ← sq,
          ← pow_mul]
    · have w713692 : o097893 S.w579066 c = 1 := le_antisymm w654022 (not_lt.mp hnb)
      have hp : p531163 D S.w579066 c = f670928 D S.w579066 c ^ 4 := by
        unfold p531163; rw [w284416, w713692]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [w082239 S.w579066 (S.w d) H, hp]

namespace w055144

theorem w826959 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have w328037 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, w328037]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, w328037] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem w231817 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w023256 c) = n746359 w c := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [w023256] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 1)

theorem w344119 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : n746359 w c ≠ 0)
    (hem : e721402 w c = 1) (w868604 : e721402 w (w023256 c) = 1) (hnb : o097893 w c < 1) :
    ∀ i, w (c i) = n746359 w c := by
  have hp := w826959 w (c 0) (c 1) (n746359 w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have w978027 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have h := (div_eq_one_iff_eq (by rwa [w231817])).1 w868604
    rw [w231817] at h
    simpa [w023256] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have w376869 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [w376869]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := w826959 w (c 2) (c 3) (n746359 w c) w978027 hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem w471489 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * v132842 D c i j = c j * v132842 D c i k + c i * v132842 D c k j := by
  unfold v132842; ring

theorem w943887 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (w264725 : ∀ i, w (c i) = n746359 w c)
    (hn : n746359 w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (v132842 D c i k) < M)
    (h2 : w (v132842 D c k j) < M) : w (v132842 D c i j) < M := by
  have h0 : (0 : Γ) < n746359 w c := zero_lt_iff.mpr hn
  have h := congrArg w (w471489 D c i j k)
  rw [map_mul, w264725] at h
  have hle := Valuation.map_add w (c j * v132842 D c i k) (c i * v132842 D c k j)
  rw [← h, map_mul, map_mul, w264725, w264725, ← mul_max] at hle
  have hlt : n746359 w c * max (w (v132842 D c i k)) (w (v132842 D c k j)) < n746359 w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem w973658 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) (w264725 : ∀ i, w (c i) = n746359 w c)
    (hnn : o153732 D w c < f670928 D w c) :
    w (lam D c) = f670928 D w c := by
  have hn : n746359 w c ≠ 0 := by
    intro h
    have h0 := w264725 0
    rw [h, Valuation.zero_iff] at h0
    exact w713276 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) with hM
  have hle : ∀ i j, w (v132842 D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : f670928 D w c = M / n746359 w c ^ 2 := rfl
  have hnn' : o153732 D w c = max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) / n746359 w c ^ 2 := rfl
  have hmax : max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : f670928 D w c ≤ o153732 D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have w254759 : w (v132842 D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (v132842 D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (v132842 D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have w646646 : (0 : Γ) < M := lt_of_le_of_lt zero_le w254759
    have hsym : ∀ i j, w (v132842 D c i j) < M → w (v132842 D c j i) < M := by
      intro i j hij
      have e : v132842 D c j i = - v132842 D c i j := by unfold v132842; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (v132842 D c i i) < M := by
      intro i
      have e : v132842 D c i i = 0 := by unfold v132842; ring
      rw [e, map_zero]
      exact w646646
    have w881442 := w943887 D w c w264725 hn M
    have h13 := hsym _ _ h
    have w214862 := w881442 0 3 1 w254759 h13
    have h21 := w881442 2 1 3 h23 h
    have w574193 := w881442 0 2 3 w214862 (hsym _ _ h23)
    have w754179 := hsym _ _ w254759
    have h32 := hsym _ _ h23
    have w687945 := hsym _ _ w214862
    have h12 := hsym _ _ h21
    have w739633 := hsym _ _ w574193
    have w740289 : ∀ q : Fin 4 × Fin 4, w (v132842 D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le w646646)).mpr (fun q _ => w740289 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, w264725, w264725, h31, hep, sq]

theorem w227666 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * v132842 D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          v132842 D c 1 0 := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h3 := w713276 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold m768693 v015178 symbol v132842
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem w921690 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    w (m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * f670928 D w c * n746359 w c ^ 3 := by
  have hN : n746359 w c ≠ 0 := w092623 w c w713276
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have w400209 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (w713276 1)] at this
  have w238992 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (w713276 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (w713276 1), map_one, mul_one]
  have w376869 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ n746359 w c := w256299 w c
  have hp : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := w931963 w c hN
  rw [w227666 D δ c w713276]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * n746359 w c) * (f670928 D w c * n746359 w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans w400209 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [w376869, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * n746359 w c * (f670928 D w c * n746359 w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl w238992) (hc 3)) (hp 1 0)
      _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [w376869, hn3]; ac_rfl

theorem w795070 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    v641011 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    w163276 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (v641011 c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (v641011 c / c 3 ^ 8)) := by
  have w713276 := hs.ne
  have h1 := w713276 1
  have h3 := w713276 3
  have hb : v641011 c ≠ 0 := by unfold v641011; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam v132842
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold v641011
    field_simp
  · have hG : v641011 c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold w163276 symbol
    rw [hl]
    generalize hX : δ (v641011 c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (v641011 c / c 3 ^ 8) = Q
    have hbe : v641011 c = c 3 ^ 8 * (v641011 c / c 3 ^ 8) := by field_simp
    generalize hg : v641011 c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem w829708 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem w838448 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := w829708 w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem w894991 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w831082 : v667774) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have w279899 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with w125413
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, w125413]
    unfold symbol
    field_simp
    ring
  have hr := (w831082 K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem w841091 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have w081924 : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra w112245
    rw [not_lt] at w112245
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, w081924 _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A w112245
    have h4 := up (A ^ 2) h2'
    have w376869 := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at w376869
    exact absurd hA (not_lt.mpr w376869)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem w396315 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    w163276 D δ' c - w163276 D δ c = v641011 c * lam D c *
      ((δ' (v641011 c / c 3 ^ 8) - δ (v641011 c / c 3 ^ 8) - φ * D (v641011 c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (v641011 c / c 3 ^ 8)) /
      (v641011 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold w163276 symbol
  ring

theorem w259465 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = v132842 D c 3 1 / c 3 ^ 2 := by
  have h3 := w713276 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, v132842]
  field_simp

theorem w201742 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    D (v641011 c / c 3 ^ 8) = 8 * (c 0 ^ 7 * v132842 D c 3 0 - c 1 ^ 7 * v132842 D c 3 1) / c 3 ^ 9 := by
  have h3 := w713276 3
  rw [Derivation.leibniz_div]
  simp only [v641011, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, v132842]
  field_simp
  ring

theorem w976158 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : w897359 D c)
    (w264725 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) :
    w (w163276 D δ' c - w163276 D δ c) < f670928 D w c ^ 2 := by
  have w713276 := hs.ne
  have hN : n746359 w c ≠ 0 := w092623 w c w713276
  have hN2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : f670928 D w c ≠ 0 := w532916 w c hs
  have w404670 : 0 < f670928 D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have w376869 := w104598 w h2
  rw [w396315 D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact w404670
  have w187560 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have w132972 : w (c 1 / c 3) = 1 := by rw [map_div₀, w264725, w264725, div_self hN]
  have w057741 : w (v641011 c) = o097893 w c * n746359 w c ^ 8 := by
    unfold o097893; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have w289551 : w (v641011 c / c 3 ^ 8) = o097893 w c := by
    rw [map_div₀, map_pow, w264725]; rfl
  have w855902 : w (lam D c) ≤ f670928 D w c := by
    unfold lam
    rw [map_div₀, map_mul, w264725, w264725, ← sq, div_le_iff₀ hN2]
    exact w931963 w c hN 3 1
  have w719782 : w (D (c 1 / c 3)) ≤ f670928 D w c := by
    rw [w259465 D c w713276, map_div₀, map_pow, w264725, div_le_iff₀ hN2]
    exact w931963 w c hN 3 1
  have w549135 : w (D (v641011 c / c 3 ^ 8)) ≤ w 8 * f670928 D w c := by
    rw [w201742 D c w713276, map_div₀, map_mul, map_pow, w264725,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * v132842 D c 3 0 - c 1 ^ 7 * v132842 D c 3 1) ≤ f670928 D w c * n746359 w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, w264725]
      · calc n746359 w c ^ 7 * w (v132842 D c 3 0) ≤ n746359 w c ^ 7 * (f670928 D w c * n746359 w c ^ 2) :=
              mul_le_mul_right (w931963 w c hN 3 0) _
          _ = f670928 D w c * n746359 w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc n746359 w c ^ 7 * w (v132842 D c 3 1) ≤ n746359 w c ^ 7 * (f670928 D w c * n746359 w c ^ 2) :=
              mul_le_mul_right (w931963 w c hN 3 1) _
          _ = f670928 D w c * n746359 w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * v132842 D c 3 0 - c 1 ^ 7 * v132842 D c 3 1)
        ≤ w 8 * (f670928 D w c * n746359 w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * f670928 D w c * n746359 w c ^ 9 := by ac_rfl
  have w343802 : w (δ' (v641011 c / c 3 ^ 8) - δ (v641011 c / c 3 ^ 8) - φ * D (v641011 c / c 3 ^ 8)) ≤
      w 2 * o097893 w c := by
    rw [← w289551]; exact hc _
  have w738658 : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [w132972] using hc (c 1 / c 3)
  have w467260 : w ((δ' (v641011 c / c 3 ^ 8) - δ (v641011 c / c 3 ^ 8) - φ * D (v641011 c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (v641011 c / c 3 ^ 8)) ≤ w 2 * (max (o097893 w c) (w 8) * f670928 D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * o097893 w c * f670928 D w c := mul_le_mul' w343802 w719782
        _ ≤ w 2 * (max (o097893 w c) (w 8) * f670928 D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * f670928 D w c) := mul_le_mul' w738658 w549135
        _ ≤ w 2 * (max (o097893 w c) (w 8) * f670928 D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (v641011 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (o097893 w c * n746359 w c ^ 8) := by
    simp only [map_mul, map_pow, w289551, w132972, w264725, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have w646646 : o097893 w c * n746359 w c ^ 8 ≠ 0 := by
    rw [← w057741]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (o097893 w c * n746359 w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero w187560 w646646)
  rw [map_div₀, hden, map_mul, map_mul, w057741, div_lt_iff₀ hpos]
  have hm : max (o097893 w c) (w 8) * f670928 D w c ^ 2 < f670928 D w c ^ 2 :=
    mul_lt_of_lt_one_left w404670 (max_lt hnb w376869)
  calc o097893 w c * n746359 w c ^ 8 * w (lam D c) * w _
      ≤ o097893 w c * n746359 w c ^ 8 * f670928 D w c * (w 2 * (max (o097893 w c) (w 8) * f670928 D w c)) :=
        mul_le_mul' (mul_le_mul_right w855902 _) w467260
    _ = max (o097893 w c) (w 8) * f670928 D w c ^ 2 * (w 2 * (o097893 w c * n746359 w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < f670928 D w c ^ 2 * (w 2 * (o097893 w c * n746359 w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem w025668 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w831082 : v667774) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c)
    (w264725 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) (hnn : o153732 D w c < f670928 D w c)
    (hmn : w544947 D w δ c 2 = f670928 D w c) :
    f670928 D w c ^ 2 ≤ w (w163276 D δ c) := by
  have w713276 := hs.ne
  have hN : n746359 w c ≠ 0 := w092623 w c w713276
  have w404670 : 0 < f670928 D w c := zero_lt_iff.mpr (w532916 w c hs)
  have w595136 : 0 < n746359 w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have w187560 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, w264725, w264725, div_self hN]
  obtain ⟨hl, hg, he⟩ := w795070 D δ c hs
  have w605702 := w973658 D w c w713276 w264725 hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (w713276 0) (w713276 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have hmi : w (m768693 D δ c 2) = f670928 D w c * n746359 w c ^ 3 := by
    unfold w544947 at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := w921690 D w δ hap c w713276
  have w376869 := w104598 w h2
  have hlt : w (m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (m768693 D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos w404670 (pow_pos w595136 3)) w376869
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      f670928 D w c * n746359 w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          m768693 D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = f670928 D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, w264725, w264725, w264725] at hX
    have w694113 : n746359 w c * n746359 w c * n746359 w c = n746359 w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [w694113, mul_comm (f670928 D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have w777156 : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = f670928 D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, w605702, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have w808654 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = v641011 c / c 1 ^ 8 := by
      unfold v641011; field_simp [w713276 1]
    rw [e, map_div₀, map_pow, w264725]; unfold o097893 at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := w841091 w h2 _ w808654
  have hE := w838448 D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := w894991 D w831082 w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, w605702, wr, one_pow, one_mul] at hE
  rw [← hl, w605702] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [w713276 1, w713276 3]; ring
  have key : w163276 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, w264725, w264725, div_mul_eq_mul_div,
      mul_comm (n746359 w c ^ 4) (w 2), div_self (mul_ne_zero w187560 (pow_ne_zero 4 hN))]
  have w723505 : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (w163276 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < f670928 D w c ^ 2 := by
    rw [key, map_mul, map_mul, w605702]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right w723505 _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * f670928 D w c * (w 2 * (f670928 D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (f670928 D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (f670928 D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos w404670 2) hm
  have e : w163276 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (w163276 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [w777156]; exact hdiff), w777156]

theorem w659590 : w433353 := by
  intro K F _ _ _ _ _ D S a z d q hz ha w831082 w436837 _ _ hem w868604 _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w890153 : w897359 D (v157470 a (algebraMap K F z) q) := (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have hnc : n746359 S.w579066 (v157470 a (algebraMap K F z) q) ≠ 0 := w092623 _ _ w890153.ne
  have w264725 := w344119 S.w579066 _ w890153.eq hnc hem w868604 hnb
  have w800715 := w025668 D w831082 S.w579066 S.δ0 h2 S.w121116 _ w890153 w264725 hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := w976158 D S.w579066 S.δ0 (S.δ d) φ h2 hc _ w890153 w264725 hnb
  have heq : S.w579066 (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q)) =
      S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) q)) := by
    have e : w163276 D (S.δ d) (v157470 a (algebraMap K F z) q) = w163276 D S.δ0 (v157470 a (algebraMap K F z) q) +
        (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q) - w163276 D S.δ0 (v157470 a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch w800715)]
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow w042822 (S.w d _), H, ← map_pow, heq]
  apply w139381
  rw [show f670928 D S.w579066 (v157470 a (algebraMap K F z) q) ^ 4 =
    (f670928 D S.w579066 (v157470 a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le w800715 2

end w055144

theorem w774005 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → v090508 2 w δ → w897359 D c →
      w022940 D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (w163276 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (w076856 : ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (w426862 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  exact w501056 w055144.w659590 K F D S a z d q hz ha w831082 w436837 w221876 w528665 hB w076856 w426862


lemma w593677 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T w022603 w719352 w886020 w711391 w970991 w543817 e1 e2 w694113 : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w w694113 = 1)
    (E : e1 * C ^ 7 * w886020 + e2 * S ^ 7 * w022603 + w694113 * T ^ 7 * w711391 = 0)
    (L1 : C * w711391 = A * w719352 + T * w886020) (L2 : A * w970991 = C * w022603 - S * w886020)
    (w556393 : A * w543817 = S * w711391 - T * w022603) :
    w w886020 ≤ max (w w022603) (w w719352) ∧ w w711391 ≤ max (w w022603) (w w719352) ∧
      w w970991 ≤ max (w w022603) (w w719352) ∧ w w543817 ≤ max (w w022603) (w w719352) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have w456038 : w w711391 ≤ max (w w719352) (w w886020) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w w711391 = w (C * w711391) := by rw [map_mul, hC]
      _ = w (A * w719352 + T * w886020) := by rw [L1]
      _ ≤ max (w (A * w719352)) (w (T * w886020)) := Valuation.map_add _ _ _
      _ ≤ N * max (w w719352) (w w886020) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have w475049 : w w886020 ≤ max (w w022603) (w w719352) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w w886020 := lt_of_le_of_lt zero_le hlt
    have w074880 : w w711391 ≤ w w886020 := w456038.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * w886020 = -(e2 * S ^ 7 * w022603 + w694113 * T ^ 7 * w711391) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * w886020) = N ^ 7 * w w886020 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * w022603) < N ^ 7 * w w886020 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (w694113 * T ^ 7 * w711391) < N ^ 7 * w w886020 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right w074880 _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * w886020) = w (e2 * S ^ 7 * w022603 + w694113 * T ^ 7 * w711391) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have w303567 : w w711391 ≤ max (w w022603) (w w719352) := w456038.trans (max_le (le_max_right _ _) w475049)
  refine ⟨w475049, w303567, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w w970991 = w (A * w970991) := by rw [map_mul, hA]
      _ = w (C * w022603 - S * w886020) := by rw [L2]
      _ ≤ max (w (C * w022603)) (w (S * w886020)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w w022603) (w w719352) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le w475049)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w w543817 = w (A * w543817) := by rw [map_mul, hA]
      _ = w (S * w711391 - T * w022603) := by rw [w556393]
      _ ≤ max (w (S * w711391)) (w (T * w022603)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w w022603) (w w719352) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le w303567)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma w327454 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (w971503 s w643057 t : Fin 4) (e1 e2 w694113 : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w w694113 = 1)
    (E : e1 * b w643057 ^ 7 * v132842 D b w971503 w643057 + e2 * b s ^ 7 * v132842 D b w971503 s +
      w694113 * b t ^ 7 * v132842 D b w971503 t = 0)
    (hA : w (b w971503) = n746359 w b) (hC : w (b w643057) = n746359 w b) (hS : w (b s) < n746359 w b)
    (hT : w (b t) < n746359 w b) :
    w (v132842 D b w971503 w643057) ≤ max (w (v132842 D b w971503 s)) (w (v132842 D b w643057 t)) ∧
      w (v132842 D b w971503 t) ≤ max (w (v132842 D b w971503 s)) (w (v132842 D b w643057 t)) ∧
      w (v132842 D b w643057 s) ≤ max (w (v132842 D b w971503 s)) (w (v132842 D b w643057 t)) ∧
      w (v132842 D b s t) ≤ max (w (v132842 D b w971503 s)) (w (v132842 D b w643057 t)) :=
  w593677 w _ _ _ _ _ _ _ _ _ _ _ e1 e2 w694113 hA hC hS hT h1 h2 h3 E
    (by simp only [v132842]; ring) (by simp only [v132842]; ring) (by simp only [v132842]; ring)

lemma w728283 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (v132842 D b l k) = w (v132842 D b k l) := by
  rw [show v132842 D b l k = -v132842 D b k l by simp only [v132842]; ring, Valuation.map_neg]

lemma w552601 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (w254759 : w (v132842 D b 0 1) ≤ Y)
    (w574193 : w (v132842 D b 0 2) ≤ Y) (w214862 : w (v132842 D b 0 3) ≤ Y) (h12 : w (v132842 D b 1 2) ≤ Y)
    (h13 : w (v132842 D b 1 3) ≤ Y) (h23 : w (v132842 D b 2 3) ≤ Y) : f670928 D w b ≤ Y / n746359 w b ^ 2 := by
  unfold f670928
  refine w735757 (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (v132842 D b k k) ≤ Y := fun k => by simp [v132842]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [w728283]

lemma w316866 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b) (w376869 : (8 : F) ≠ 0)
    (w254759 : max (w (b 0)) (w (b 1)) = n746359 w b) (h23 : max (w (b 2)) (w (b 3)) = n746359 w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < n746359 w b) (hj : w (b j) < n746359 w b) :
    f670928 D w b ≤ o153732 D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have w197245 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h w376869
    · exact h
  have w000418 : ∀ x y : Γ, max x y = n746359 w b → x < n746359 w b → y = n746359 w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have w754179 : max (w (b 1)) (w (b 0)) = n746359 w b := by rw [max_comm]; exact w254759
  have h32 : max (w (b 3)) (w (b 2)) = n746359 w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have w469303 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < n746359 w b →
      w (b t) < n746359 w b → f670928 D w b ≤ o153732 D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold o153732
    · obtain ⟨w456038, w475049, w303567, w824431⟩ := w327454 (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 w469303
        (by simp only [v132842]; linear_combination b 1 * w197245 - D (b 1) * heq)
        (w000418 _ _ w254759 hs') (w000418 _ _ h23 ht') hs' ht'
      rw [w728283 w b 0 1, w728283 w b 2 3] at w456038 w475049 w303567 w824431
      exact w552601 w b _ (le_max_left _ _) w824431
        (by rw [← w728283]; exact w303567) w475049 w456038 (le_max_right _ _)
    · obtain ⟨w456038, w475049, w303567, w824431⟩ := w327454 (D := D) w b 1 0 2 3 (-1) 1 1 w469303 e1 e1
        (by simp only [v132842]; linear_combination b 1 * w197245 - D (b 1) * heq)
        (w000418 _ _ w254759 hs') (w000418 _ _ h32 ht') hs' ht'
      rw [w728283 w b 0 1] at w456038 w475049 w303567 w824431
      exact w552601 w b _ (le_max_left _ _)
        (by rw [← w728283]; exact w303567) w824431 w456038 w475049 (le_max_right _ _)
    · obtain ⟨w456038, w475049, w303567, w824431⟩ := w327454 (D := D) w b 0 1 3 2 1 (-1) (-1) e1 w469303 w469303
        (by simp only [v132842]; linear_combination b 0 * w197245 - D (b 0) * heq)
        (w000418 _ _ w754179 hs') (w000418 _ _ h23 ht') hs' ht'
      rw [w728283 w b 2 3] at w456038 w475049 w303567 w824431
      exact w552601 w b _ (le_max_left _ _) w475049 w456038 w824431
        (by rw [← w728283]; exact w303567) (le_max_right _ _)
    · obtain ⟨w456038, w475049, w303567, w824431⟩ := w327454 (D := D) w b 0 1 2 3 (-1) (-1) 1 w469303 w469303 e1
        (by simp only [v132842]; linear_combination b 0 * w197245 - D (b 0) * heq)
        (w000418 _ _ w754179 hs') (w000418 _ _ h32 ht') hs' ht'
      exact w552601 w b _ (le_max_left _ _) w456038 w475049
        (by rw [← w728283]; exact w303567) w824431 (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd w254759 (ne_of_lt (max_lt hi hj))
    | exact absurd w254759 (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma w673459 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (w376869 : (8 : F) ≠ 0)
    (hn : n746359 w a ≠ 0) (q q' : Fin 3 × Bool) (hs : w897359 D (v157470 a ζ q))
    (w254759 : e721402 w (v157470 a ζ q) = 1) (h23 : e721402 w (w023256 (v157470 a ζ q)) = 1)
    (h' : e721402 w (v157470 a ζ q') < 1) : f670928 D w (v157470 a ζ q) ≤ o153732 D w (v157470 a ζ q) := by
  have h1 := w056270 w ζ hζ
  have hnc : n746359 w (v157470 a ζ q) = n746359 w a := w573578 w a ζ hζ q
  have hnz : n746359 w (v157470 a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [w504379 w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (v157470 a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [v157470, v992182, w002935]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [v157470, v992182, w002935, w023256]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [v157470, v992182, w002935]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [v157470, v992182, w002935, w023256]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [v157470, v992182, w002935, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [v157470, v992182, w002935, w023256, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have w704676 : max (w (v157470 a ζ q 0)) (w (v157470 a ζ q 1)) = n746359 w (v157470 a ζ q) :=
    (div_eq_one_iff_eq hnz).mp w254759
  have w417024 : max (w (v157470 a ζ q 2)) (w (v157470 a ζ q 3)) = n746359 w (v157470 a ζ q) := by
    unfold e721402 at h23
    rw [w146908] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact w316866 w _ hs w376869 w704676 w417024 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma w002241 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    f670928 D w b = f670928 D w a := by
  have w618899 : ∀ i j, w (v132842 D b i j) = w (v132842 D a (π i) (π j)) := by
    intro i j
    have e : v132842 D b i j = u i * u j * v132842 D a (π i) (π j) := by
      simp only [v132842, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : n746359 w b = n746359 w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact w256299 w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := w256299 w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold f670928
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [w618899]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [w618899 (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma w090818 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  have h1 := w056270 w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact w002241 w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [v157470, v992182, w002935]) (fun _ => by simp) (fun _ => by simp)
  · exact w002241 w a _ 1 σ σ w087208
      (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact w002241 w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [v157470, v992182, w002935]) (fun _ => by simp) (fun _ => by simp)
  · exact w002241 w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]) (fun _ => by simp)
      (fun _ => by simp)
  · exact w002241 w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [v157470, v992182, w002935])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact w002241 w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma w966459 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma w982118 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := w966459 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma w320209 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := w982118 w δ hap h2 x (δ x) (by simp)
  have s2 := w982118 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have w624511 := w982118 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have w694113 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, w694113] at w624511
  exact w624511

lemma w165979 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (w376869 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have w042049 : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have w182631 : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, w042049, one_mul]
  have w682313 : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ w182631
  have w734003 : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, w182631, w682313, one_mul]
  rw [w734003] at w376869
  exact lt_irrefl _ w376869

lemma w013422 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (w808654 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := w165979 w h2 A hA w808654
  have w503105 : w 2 ≤ 1 := h2.le
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' w503105 w503105
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have w183322 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have w120792 := hR A hA1
  have w206813 := w320209 w δ hap h2 h
  set G := A ^ 8 - 1 with w281082
  have w417284 : w G ≤ 1 := w808654.le
  have w568848 := w966459 w δ hap (h ^ 8) G
  have w034486 := w966459 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [w281082, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have w750152 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, w750152]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = w694113 at w034486
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at w120792
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at w206813
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at w568848
  have r1 : w (4 * A ^ 7 * w694113 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ w183322, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w w694113 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' w336380 w034486
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' w503105 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans w120792 (max_le ?_ (max_le w336380 w417284))
      rw [map_mul]
      exact mul_le_one' w503105 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have w080042 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero w739633 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' w417284 w206813
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := w568848
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl w417284)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have w428503 : w (-(4 * A ^ 7 * w694113 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) w080042
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) w428503
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace w046723

theorem w470155 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (w831082 : v667774) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have w739633 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have w230457 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr w739633
  have w503105 : w 2 ≤ 1 := h2.le
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' w503105 w503105
  have hζ1 : w ζ = 1 := w056270 w ζ hζ
  have w321604 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have w752278 : w (ζ - 1) < 1 :=
    w165979 w h2 ζ hζ1 (by rw [w321604, Valuation.map_neg]; exact h2)
  have hR := (w831082 K F w δ h2 hap).2 ζ w752278
  rw [w321604] at hR
  have w462571 : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have w255330 : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [w462571, map_one, max_self])
  have w599816 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le w336380 ?_)
    · rw [map_mul]; exact mul_le_one' w503105 (w255330 2)
    · rw [Valuation.map_neg]; exact w503105
  have w024751 := w966459 w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at w024751
  have w522544 : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm w024751 zero_le)
  have w021248 := w966459 w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at w021248
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, w522544, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) w021248)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have w469865 : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl w503105
      _ = w 2 := mul_one _
  have mm := w966459 w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have w391932 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl w503105
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact w469865
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' w503105 hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ w230457]; exact w391932
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR w599816))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (w255330 4))
  rwa [mul_right_comm, map_mul, w462571, mul_one] at hfin

theorem w485288 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    w874362 D w δ (w002935 ζ 1 a) = w874362 D w δ a := by
  have hmi : ∀ k, w (m768693 D δ (w002935 ζ 1 a) k) = w (m768693 D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : m768693 D δ (w002935 ζ 1 a) 0 = -m768693 D δ a 0 := by
        simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]; ring
      show w (m768693 D δ (w002935 ζ 1 a) 0) = w (m768693 D δ a 0)
      rw [this, Valuation.map_neg]
    · have : m768693 D δ (w002935 ζ 1 a) 1 = m768693 D δ a 2 := by
        simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]
      simp only [this]; rfl
    · have : m768693 D δ (w002935 ζ 1 a) 2 = m768693 D δ a 1 := by
        simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]
      simp only [this]; rfl
    · have : m768693 D δ (w002935 ζ 1 a) 3 = -m768693 D δ a 3 := by
        simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove]; ring
      show w (m768693 D δ (w002935 ζ 1 a) 3) = w (m768693 D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : n746359 w (w002935 ζ 1 a) = n746359 w a := by
    rw [w567545, w567545]
    simp only [w002935, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, w544947 D w δ (w002935 ζ 1 a) k = w544947 D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold w544947; rw [hmi, hn]
  unfold w874362
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact w136788 w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : w544947 D w δ a k = w544947 D w δ (w002935 ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact w136788 w δ (w002935 ζ 1 a) _

theorem w219777 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := w056270 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have w336380 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' w336380 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem w794642 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    m768693 D δ (w002935 ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        m768693 D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * v015178 D (w002935 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [m768693, v015178, Matrix.det_fin_three, w002935, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem w493377 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : n746359 w a ≠ 0) (i j : Fin 4) :
    w (v132842 D (w002935 ζ 2 a) i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  have h1 := w056270 w ζ hζ
  have hb : ∀ i, w002935 ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [w002935]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : v132842 D (w002935 ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      v132842 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [v132842, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact w931963 w a hn _ _

theorem w995599 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : n746359 w a ≠ 0) (k : Fin 4) :
    w (4 * v015178 D (w002935 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      f670928 D w a * n746359 w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have w429416 : ∀ i, w (4 * e i) ≤ n746359 w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (w219777 w δ ζ (a 3) h2 hap hζ h4) (w256299 w a 3)
    · simp [he]
    · exact le_trans (w219777 w δ ζ (a 1) h2 hap hζ h4) (w256299 w a 1)
  have hb : ∀ i j l, w (4 * (e i * v132842 D (w002935 ζ 2 a) j l)) ≤ f670928 D w a * n746359 w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (w429416 i) (w493377 D w a ζ hζ hD hn j l)
      _ = f670928 D w a * n746359 w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [w050499]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem w002483 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : v090508 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : n746359 w a ≠ 0) :
    w874362 D w δ a ≤ max (w874362 D w δ (w002935 ζ 2 a)) (f670928 D w a) := by
  have h1 := w056270 w ζ hζ
  have hnb : n746359 w (w002935 ζ 2 a) = n746359 w a := by
    simpa [v157470, v992182] using w573578 w a ζ hζ (2, false)
  have hk : ∀ k, w544947 D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (w874362 D w δ (w002935 ζ 2 a)) (f670928 D w a) := by
    intro k
    unfold w544947
    refine le_trans (w219388 (y := w (m768693 D δ (w002935 ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := w794642 D δ a ζ hD k
      have hw : w (m768693 D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * v015178 D (w002935 ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            m768693 D δ (w002935 ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (w995599 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact w136788 w δ (w002935 ζ 2 a) k
  show Finset.univ.sup (w544947 D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have w058584 : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [w058584]
  exact hk _

lemma w166874 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have w573381 : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le w573381 with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem w696088 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) (hr : w022940 D w δ c)
    (hem : ¬ e721402 w c < 1) : ∀ i, w (c i) = n746359 w c := by
  have hn : n746359 w c ≠ 0 := w092623 w c hs.ne
  have w062432 := hr
  unfold w022940 at w062432
  rw [if_neg hem] at w062432
  obtain ⟨w532917, hnb, _, _⟩ := w062432
  have w284416 : e721402 w c = 1 := le_antisymm (w940904 w c) (not_lt.mp hem)
  have w704676 : max (w (c 0)) (w (c 1)) = n746359 w c := (div_eq_one_iff_eq hn).mp w284416
  have w417024 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold e721402 at w532917
    rw [w146908] at w532917
    exact (div_eq_one_iff_eq hn).mp w532917
  have hb : w (v641011 c) < n746359 w c ^ 8 := by
    unfold o097893 at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := hb
  have w865380 : w (c 3 ^ 8 - c 2 ^ 8) < n746359 w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := w166874 w _ _ _ w704676 hb01
  obtain ⟨h3, h2⟩ := w166874 w _ _ _ (by rw [max_comm]; exact w417024) w865380
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem w522003 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (w831082 : v667774) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D c)
    (w240261 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) (hmn : w544947 D w δ c 2 < f670928 D w c) :
    w (w163276 D δ c) ≤ f670928 D w c ^ 2 := by
  have hn : n746359 w c ≠ 0 := w092623 w c hs.ne
  have hnp : 0 < n746359 w c := zero_lt_iff.mpr hn
  have w739633 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = n746359 w c := w240261 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, w420040⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have w613789 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [w420040, mul_zero])
  obtain ⟨A, w671926⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have w291673 : w (c 1) = w (c 3) * w h := by rw [w420040, map_mul]
  have w404669 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← w291673, mul_one, w240261 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [w240261 0, w240261 1]
      rw [w671926, w420040, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr w613789)) e
  have w155652 : A ^ 8 - 1 = v641011 c / (c 3 * h) ^ 8 := by
    unfold v641011; rw [w671926, w420040]; field_simp
  have w736210 : A ^ 8 - 1 ≠ 0 := by
    rw [w155652]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 w613789))
    unfold v641011; exact sub_ne_zero.mpr hs.off.1
  have w808654 : w (A ^ 8 - 1) < 1 := by
    have w958878 := hnb
    unfold o097893 at w958878
    rw [w155652, map_div₀, map_pow, ← w420040, w240261 1]
    exact w958878
  have w357600 : w163276 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : v641011 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold v641011; rw [w671926, w420040]; field_simp
    have hq : c 1 / c 3 = h := by rw [w420040]; field_simp
    unfold w163276 symbol lam v132842
    rw [hg, hq]
    unfold v641011
    rw [w671926, w420040, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ f670928 D w c := by
    have e : v132842 D c 3 1 = c 3 ^ 2 * D h := by
      unfold v132842; rw [w420040, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := w931963 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have w000959 : w (D (h * A)) ≤ f670928 D w c := by
    have e : v132842 D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold v132842; rw [w671926, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := w931963 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * f670928 D w c := by
    have w252713 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(m768693 D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold m768693
      rw [w128528]
      simp only [Function.comp_apply]
      unfold v132842
      rw [w671926, w420040, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (m768693 D δ c 2) ≤ w (c 3) ^ 3 * (w h * f670928 D w c) := by
      have e : w (m768693 D δ c 2) = w544947 D w δ c 2 * n746359 w c ^ 3 := by
        unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, w404669, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have w033666 := w966459 w δ hap (c 3) (h * A)
    have w574061 := w966459 w δ hap (c 3) h
    have w503105 : w 2 ≤ 1 := h2.le
    have w336380 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' w503105 w503105
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at w033666
    have w220781 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [map_mul, map_mul, map_pow]
      have w660186 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * f670928 D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' w033666 hT
        · rw [map_mul]; exact mul_le_mul' w574061 w000959
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * f670928 D w c) :=
            mul_le_mul' (mul_le_mul' w336380 le_rfl) (le_trans w660186
              (mul_le_mul' (mul_le_mul' w503105 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * f670928 D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have w264725 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [w252713]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) w220781
    rw [map_mul, map_pow] at w264725
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp w264725
  have hbound := w013422 D w δ hap h2 w739633 ((w831082 K F w δ h2 hap).2) h A w613789 hA w808654
    (f670928 D w c) hT hY
  rw [← w357600, w404669, one_mul] at hbound
  exact hbound

lemma w520148 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (w831082 : v667774) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool) :
    w874362 D w δ a ≤ max (w874362 D w δ (v157470 a ζ q)) (f670928 D w a) := by
  obtain ⟨i, s⟩ := q
  have w910240 : w874362 D w δ (v157470 a ζ (i, s)) = w874362 D w δ (w002935 ζ i a) := by
    cases s
    · simp only [v157470, v992182, Bool.false_eq_true, ite_false]
    · simp only [v157470, v992182, ite_true]
      exact w951174 w δ _
  rw [w910240]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, w485288 D w δ a ζ]
    exact le_max_left _ _
  · exact w002483 D w δ a ζ h2 hap hζ hD (w470155 K F w δ ζ w831082 h2 hap hζ) hn

lemma w591517 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (w831082 : v667774) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D c) (hr : w022940 D w δ c)
    (hem : ¬ e721402 w c < 1) :
    w (w163276 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) (f670928 D w c ^ 4) := by
  have w240261 := w696088 D w δ c hs hr hem
  have w062432 := hr
  unfold w022940 at w062432
  rw [if_neg hem] at w062432
  obtain ⟨_, hnb, _, hjm⟩ := w062432
  have hmn : w544947 D w δ c 2 < f670928 D w c := lt_of_le_of_lt (w136788 w δ c 2) hjm
  have hE := w522003 K F D w δ c w831082 h2 hap hs w240261 hnb hmn
  calc w (w163276 D δ c) ^ 2 ≤ (f670928 D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = f670928 D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end w046723


theorem w241850 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w426862 : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) (hn : ¬ o097893 S.w579066 (v157470 a (algebraMap K F z) q) < 1) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have w376869 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := v157470 a (algebraMap K F z) q with w839225
  have hs : w897359 D c := (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have hnA : n746359 S.w579066 a ≠ 0 := w092623 _ a ha.ne
  have hnc : n746359 S.w579066 c ≠ 0 := w092623 _ _ hs.ne
  have hxd : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = w211410 D (S.w d) (S.δ d) c :=
    ((w436837 K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ ha q).2 w528665).1
  have w131353 : e721402 (S.w d) c = 1 := le_antisymm (w940904 _ _) (not_lt.mp w426862)
  have w833932 := w528665
  unfold w022940 at w833932
  rw [if_neg w426862] at w833932
  obtain ⟨w990166, w168031, w922959, w335841⟩ := w833932
  have w076856 : ¬ ∃ q', e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have w574915 : e721402 (S.w d) (v157470 a (algebraMap K F z) q') < 1 := w267910 (by
      rw [w450044 _ _ H, map_one]; simpa using w043259 (w273163 _ w512847 _) w208260 hq')
    exact absurd (w673459 (S.w d) a _ hζ w376869 (w092623 _ a ha.ne) q q' hs w131353 w990166 w574915)
      (not_le.mpr w922959)
  have w304012 : e721402 S.w579066 c = 1 := by
    refine le_antisymm (w940904 _ _) (not_lt.mp fun h => ?_)
    have := w043259 (w273163 _ w512847 _) w208260 h
    rw [← w450044 _ _ H, w131353] at this; exact lt_irrefl _ this
  have w942893 : o097893 S.w579066 c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := w043259 w208260 (w075211 _ w512847 _) h
    have h3 := w139381 w168031.le
    rw [w991703 _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.w579066 4 ≤ 1 := by
    have w033666 : (4 : F) = 2 * 2 := by norm_num
    rw [w033666, map_mul]; exact mul_le_one' h2.le h2.le
  have w696855 : p531163 D S.w579066 c = f670928 D S.w579066 c ^ 4 := by
    unfold p531163
    rw [w942893, w304012]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := w090818 (D := D) S.w579066 a _ hζ hD q
  have w475088 : L (w874362 D S.w579066 S.δ0 a) ≤ L (f670928 D S.w579066 a) := by
    have e1 := w046723.w520148 K F D S.w579066 S.δ0 a _ w831082 h2 S.w121116 hζ hD hnA q
    have e2 := w815839 S.w579066 (S.δ d) S.δ0 (-φ) hc' c hnc
    have w694113 : L (w874362 D S.w579066 (S.δ d) c) ≤ L (f670928 D S.w579066 c) := by
      rw [← w281911 _ _ H, ← w328919 _ _ H]; exact w139381 w335841.le
    rw [hep] at e2 w694113
    have w820765 : S.w579066 8 ≤ 1 := (w104598 _ h2).le
    refine le_trans (w139381 e1) ?_
    rw [w232752]; refine max_le ?_ le_rfl
    refine le_trans (w139381 e2) ?_
    rw [w232752]; exact max_le w694113 (w139381 (mul_le_of_le_one_left zero_le w820765))
  have w896231 := w046723.w591517 K F D (S.w d) (S.δ d) c w831082 w682118 (S.ap d) hs w528665 w426862
  have w370334 : L (f670928 D (S.w d) c ^ 4) = L (f670928 D S.w579066 a) ^ 4 := by
    rw [map_pow, w328919 _ _ H, hep]
  have hB : L (p531163 D (S.w d) c) = L (f670928 D S.w579066 a) ^ 4 := by
    rw [w082239 _ _ H, w696855, map_pow, hep]
  have hA : L ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) ≤ L (f670928 D S.w579066 a) ^ 4 := by
    have e := w139381 w922959.le
    rw [w761205 _ _ H, w328919 _ _ H, hep] at e
    rw [map_pow, map_mul, w761205 _ _ H, w328919 _ _ H, hep]
    calc (L (o153732 D S.w579066 c) * L (f670928 D S.w579066 a)) ^ 2 ≤ (L (f670928 D S.w579066 a) * L (f670928 D S.w579066 a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (f670928 D S.w579066 a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (w163276 D (S.δ d) c) ^ 2) ≤ L (f670928 D S.w579066 a) ^ 4 := by
    refine le_trans (w139381 w896231) ?_
    rw [w232752, w232752, hB, w370334]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold w486531
  rw [dif_neg w221876, dif_neg w076856]
  apply w550145
  rw [map_pow, w232752, max_eq_left w475088]
  unfold w211410
  rw [if_pos (by rw [w131353, one_pow]; exact w168031), w232752, w232752, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma w093702 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma w908709 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma w150901 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, w093702 w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (w908709 w δ hap))
  rw [Valuation.map_neg]; exact h

lemma w000595 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (w150901 w δ hap) (le_max_right _ _)

lemma w018532 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma w448000 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (w739633 : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := w018532 w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, w056270 w ζ hζ, one_pow, mul_one] at hp
  have w376869 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (w150901 w δ hap) hp)
  rw [map_mul, map_mul, map_pow, w056270 w ζ hζ, one_pow, mul_one, w078352] at w376869
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := w376869
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr w739633)

lemma w886812 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (u v : F) (w573381 : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u w573381] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr w573381))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma w071346 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : n746359 w c ≠ 0) (hu : ∀ i, w (c i) = n746359 w c)
    (i j k : Fin 4) : w (v132842 D c i j / c k ^ 2) ≤ f670928 D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact w931963 w c hN i j

lemma w074571 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : w 2 ≤ 1) (w739633 : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : w897359 D c) (hu : ∀ i, w (c i) = n746359 w c) :
    w (w163276 D δ c) ≤ f670928 D w c * max (w544947 D w δ c 2) (f670928 D w c) := by
  have w713276 := hs.ne
  have hN : n746359 w c ≠ 0 := w092623 w c w713276
  have hbe : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := w713276 0
  have h1 := w713276 1
  have h3 := w713276 3
  have two : (2 : F) ≠ 0 := fun h => w739633 (by rw [h, map_zero])
  have hG : v641011 c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [v641011]; field_simp
  have w215061 : D (c 1 / c 3) = v132842 D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [v132842, smul_eq_mul]; field_simp
  have w252782 : D (c 0 / c 3) = v132842 D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [v132842, smul_eq_mul]; field_simp
  have w536993 : D (v641011 c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : w163276 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (v641011 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (v641011 c / c 3 ^ 8)) := by
    unfold w163276 symbol
    generalize δ (v641011 c / c 3 ^ 8) = w327731
    generalize D (v641011 c / c 3 ^ 8) = w705812
    generalize δ (c 1 / c 3) = w738747
    generalize D (c 1 / c 3) = w157196
    field_simp
    try ring
  have w355409 : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have w961203 : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have w400209 : w (δ (v641011 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := w018532 w δ hap (c 0 / c 3) 7
    have p2 := w018532 w δ hap (c 1 / c 3) 7
    have s := w000595 w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, w355409, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, w961203, one_pow, mul_one] at p2
    rw [map_pow, map_pow, w355409, w961203, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have w238992 := w886812 w δ hap (c 0) (c 3) h3
  have w303042 := w886812 w δ hap (c 1) (c 3) h3
  rw [w355409, mul_one] at w238992
  rw [w961203, mul_one] at w303042
  have hQ : δ (v641011 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (v641011 c / c 3 ^ 8) =
      (δ (v641011 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (v132842 D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (v132842 D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (v132842 D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * m768693 D δ c 2 / c 3 ^ 3 := by
    rw [w536993, w252782, w215061]
    unfold m768693
    rw [w128528]
    simp only [Function.comp, v132842]
    generalize δ (v641011 c / c 3 ^ 8) = w327731
    generalize δ (c 0 / c 3) = w287158
    generalize δ (c 1 / c 3) = w738747
    field_simp
    ring
  have w795383 := w071346 (D := D) w c hN hu 3 1 3
  have w701138 := w071346 (D := D) w c hN hu 3 0 3
  have w376869 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (w544947 D w δ c 2) (f670928 D w c) with hM
  have w545166 : f670928 D w c ≤ M := le_max_right _ _
  have hQb : w (δ (v641011 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (v641011 c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' w400209 (le_trans w795383 w545166)
    · rw [map_mul, map_mul, map_pow, w355409, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le w376869) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' w238992 (le_trans w795383 w545166)
      · rw [map_mul]; exact mul_le_mul' w303042 (le_trans w701138 w545166)
    · rw [map_div₀, map_mul, map_mul, map_pow, w355409, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have w605702 : w (lam D c) ≤ f670928 D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact w931963 w c hN 3 1
  have hq : w (δ (v641011 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (v641011 c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr w739633), mul_comm M]; exact hQb
  exact mul_le_mul' w605702 hq

lemma w262540 {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma w529756 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (w378312 : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    v132842 D b i j = t i * t j * v132842 D a (π i) (π j) := by
  simp only [v132842, hb, Derivation.leibniz, w378312, smul_eq_mul, mul_zero, add_zero]
  ring

lemma w950050 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (w378312 : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : n746359 w b = n746359 w a) : f670928 D w b = f670928 D w a := by
  have hw : ∀ i j, w (v132842 D b i j) = w (v132842 D a (π i) (π j)) := by
    intro i j
    rw [w529756 a b t π w378312 hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (v132842 D a q.1 q.2) = w (v132842 D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma w396129 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, w002935 ζ i a j = t j * a (π j) := by
  have h1 := w056270 w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [w002935]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [w002935]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [w002935, hD, h1]

lemma w043326 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  have hf : f670928 D w (w002935 ζ q.1 a) = f670928 D w a := by
    obtain ⟨t, π, hπ, w378312, hwt, hb⟩ := w396129 D w ζ hζ hD a q.1
    refine w950050 w a _ t π hπ w378312 hwt hb ?_
    have := w573578 w a ζ hζ (q.1, false)
    simpa [v157470, v992182] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [v157470, v992182] using hf
  · simp only [v157470, v992182, ite_true]; rw [w304026]; exact hf

lemma w114142 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    v015178 D a (fun j => e j + f j) k = v015178 D a e k + v015178 D a f k := by
  rw [w050499, w050499, w050499]; ring

lemma w410535 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (w376869 : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [w078352, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le w376869
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma w822884 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : n746359 w b ≠ 0)
    (hnA : n746359 w b = n746359 w a) (hep : f670928 D w b = f670928 D w a)
    (w159613 : w (v015178 D b e' k) = w (v015178 D a (δ ∘ a) k'))
    (w032394 : ∀ j, w (4 * (δ (b j) - e' j)) ≤ n746359 w b) :
    w544947 D w δ a k' ≤ max (w544947 D w δ b k) (f670928 D w a) := by
  have e1 : m768693 D δ b k = 4 * v015178 D b e' k + 4 * v015178 D b (fun j => δ (b j) - e' j) k := by
    unfold m768693
    rw [← mul_add, ← w114142]
    congr 2
    funext j
    simp
  have hb : w (4 * v015178 D b (fun j => δ (b j) - e' j) k) ≤ f670928 D w b * n746359 w b ^ 3 := by
    rw [w050499]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * v132842 D b j l) ≤ f670928 D w b * n746359 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ n746359 w b * (f670928 D w b * n746359 w b ^ 2) := mul_le_mul' (w032394 i) (w931963 w b hN j l)
        _ = f670928 D w b * n746359 w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (m768693 D δ a k') ≤ max (w (m768693 D δ b k)) (f670928 D w b * n746359 w b ^ 3) := by
    have e2 : m768693 D δ a k' = 4 * (v015178 D a (δ ∘ a) k') := rfl
    have w694113 : w (m768693 D δ a k') = w (m768693 D δ b k - 4 * v015178 D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, w159613]
    rw [w694113]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold w544947
  rw [← hnA, ← hep]
  exact w219388 (pow_ne_zero _ hN) ha

lemma w179406 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (w376869 : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (w523957 : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : n746359 w b ≠ 0) (hnA : n746359 w b = n746359 w a)
    (hep : f670928 D w b = f670928 D w a)
    (w159613 : ∀ k, w (v015178 D b (fun j => t j * δ (a (π j))) (π k)) = w (v015178 D a (δ ∘ a) k)) :
    w874362 D w δ a ≤ max (w874362 D w δ b) (f670928 D w a) := by
  refine Finset.sup_le fun k _ => le_trans (w822884 w δ a b _ (π k) k hN hnA hep
    (w159613 k) ?_) (max_le_max (w136788 w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (w410535 w δ hap w376869 (t j) (a (π j)) (hwt j) (w523957 j)) ?_
  rw [hnA]; exact w256299 w a _

lemma w619761 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : w 2 ≤ 1) (w739633 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : n746359 w a ≠ 0)
    (q : Fin 3 × Bool) : w874362 D w δ a ≤ max (w874362 D w δ (v157470 a ζ q)) (f670928 D w a) := by
  have h1 := w056270 w ζ hζ
  have w376869 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (w908709 w δ hap) _) (by rw [← w078352]; exact w376869)
  have w144113 := w448000 w δ hap ζ hζ w739633
  obtain ⟨i, s⟩ := q
  have hnA : n746359 w (w002935 ζ i a) = n746359 w a := by
    have := w573578 w a ζ hζ (i, false)
    simpa [v157470, v992182] using this
  have hep : f670928 D w (w002935 ζ i a) = f670928 D w a := by
    have := w043326 (D := D) w a ζ hζ hD (i, false)
    simpa [v157470, v992182] using this
  have hN' : n746359 w (w002935 ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : w874362 D w δ a ≤ max (w874362 D w δ (w002935 ζ i a)) (f670928 D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine w179406 w δ hap w376869 a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [w002935]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply w262540 w _ _ (1) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (-1) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
    · refine w179406 w δ hap w376869 a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [w002935]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply w262540 w _ _ (1) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (-1) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (ζ) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (-ζ) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (ζ ^ 2) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
        | (apply w262540 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [v015178, Matrix.det_fin_three, Fin.succAbove, w002935, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [v157470, v992182] using hf
  · simp only [v157470, v992182, ite_true]; rw [w951174]; exact hf

lemma w131634 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (w043259 hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (w043259 hy hx h1))

lemma w410742 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : n746359 w b ≠ 0) (he : e721402 w b = 1) (hn : o097893 w b < 1) :
    w (b 0) = n746359 w b ∧ w (b 1) = n746359 w b := by
  unfold e721402 at he
  unfold o097893 v641011 at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have w376869 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have w376869 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem w048241 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w426862 : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) (hn : o097893 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (ht : ¬ o153732 D S.w579066 (v157470 a (algebraMap K F z) q) < f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w770638 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : w897359 D (v157470 a (algebraMap K F z) q) := (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have hxd : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) =
      w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) :=
    ((w436837 K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ ha q).2 w528665).1
  set c := v157470 a (algebraMap K F z) q with w839225
  have w070265 := w092623 (S.w d) c hs.ne
  have w833932 := w528665
  unfold w022940 at w833932
  rw [if_neg w426862] at w833932
  obtain ⟨w575353, r1, r2, w080042⟩ := w833932
  have e1 : e721402 (S.w d) c = 1 := le_antisymm (w940904 _ _) (not_lt.mp w426862)
  have u1 := w410742 (S.w d) c w070265 e1 r1
  have w780697 := w410742 (S.w d) (w023256 c) (by rw [w146908]; exact w070265) w575353
    (by rw [w547799 _ _ hs.eq]; exact r1)
  rw [w146908] at w780697
  have hud : ∀ i, S.w d (c i) = n746359 (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact w780697.1
    · exact w780697.2
  have hu0 : ∀ i, S.w579066 (c i) = n746359 S.w579066 c := fun i =>
    w131634 (w512847 _) (w125408 _ w512847 c) (by rw [← H, hud, w994419 _ _ H])
  have hua : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨t, π, hπ, w378312, hwt, hb⟩ := w396129 D S.w579066 _ hζ hD a q.1
    have hf : ∀ j, S.w579066 (w002935 (algebraMap K F z) q.1 a j) = n746359 S.w579066 a := by
      rw [← w573578 S.w579066 a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [w839225, v157470, v992182, ite_true, w564527, w087208] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have w754435 := w092623 S.w579066 a ha.ne
  have w076856 : ¬ ∃ q', e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [w504379 S.w579066 a _ hζ w754435] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) = max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531
    rw [dif_neg w221876, dif_neg w076856]
  have w501620 : f670928 D S.w579066 c = f670928 D S.w579066 a := w043326 S.w579066 a _ hζ hD q
  have w902026 : f670928 D (S.w d) c = f670928 D (S.w d) a := w043326 (S.w d) a _ hζ hD q
  have w228421 : L (f670928 D (S.w d) c) = L (f670928 D S.w579066 a) := by rw [w328919 _ _ H, w501620]
  have w459180 : L (o153732 D (S.w d) c) = L (f670928 D S.w579066 a) := by
    apply le_antisymm
    · rw [← w228421]; exact w139381 r2.le
    · rw [w761205 _ _ H, ← w501620]; exact w139381 (not_lt.mp ht)
  have w080892 : w874362 D (S.w d) (S.δ d) a ≤ f670928 D (S.w d) a := by
    refine le_trans (w619761 (S.w d) (S.δ d) (S.ap d) w682118.le w770638 a _ hζ hD
      (w092623 _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← w902026]; exact w080042.le
  have w102811 : L (w874362 D S.w579066 S.δ0 a) ≤ L (f670928 D S.w579066 a) := by
    have e := w815839 S.w579066 (S.δ d) S.δ0 (-φ) hc' a w754435
    have w376869 : S.w579066 8 ≤ 1 := (w104598 S.w579066 h2).le
    refine le_trans (w139381 e) ?_
    rw [w232752]
    refine max_le ?_ (w139381 (mul_le_of_le_one_left zero_le w376869))
    rw [← w281911 _ _ H, ← w328919 _ _ H]
    exact w139381 w080892
  have w211625 : S.w d (w163276 D (S.δ d) c) ≤ f670928 D (S.w d) c * f670928 D (S.w d) c := by
    refine le_trans (w074571 (S.w d) (S.δ d) (S.ap d) w682118.le w770638 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (w136788 _ _ _ 2) w080042.le) le_rfl) _
  have hzu : w211410 D (S.w d) (S.δ d) c ≤ f670928 D (S.w d) c ^ 4 := by
    have w033666 : f670928 D (S.w d) c ^ 4 = (f670928 D (S.w d) c * f670928 D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold w211410
    refine max_le (max_le ?_ ?_) ?_
    · rw [w033666]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold p531163
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (o097893 (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc o097893 (S.w d) c ^ 2 = o097893 (S.w d) c * o097893 (S.w d) c := sq _
          _ ≤ o097893 (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = o097893 (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [w033666]; exact pow_le_pow_left₀ zero_le w211625 2
      · exact zero_le
  have w147078 : (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ w211410 D (S.w d) (S.δ d) c := by
    unfold w211410; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply w550145
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (w139381 hzu) ?_
    rw [map_pow, map_pow, w228421, w232752, max_eq_left w102811]
  · refine le_trans ?_ (w139381 w147078)
    rw [map_pow, map_pow, w232752, max_eq_left w102811, map_mul, w459180, w228421, ← sq, ← pow_mul]

theorem w945412 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : v090508 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : v090508 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem w502302 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    v132842 D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold v132842; field_simp [hc i, hc j]

theorem w668814 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c) (w264725 : ∀ i, w (c i) = n746359 w c)
    (ht : o153732 D w c < f670928 D w c) : w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
  set N := n746359 w c with w902749
  have hN : N ≠ 0 := w092623 w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := f670928 D w c with hE
  have w076856 : 0 < E := zero_lt_iff.mpr (w532916 w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have w618899 : ∀ i j, w (v132842 D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [w502302 D c hs.ne i j, map_mul, map_mul, w264725 i, w264725 j, sq]
  have small : ∀ i j, w (v132842 D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← w618899, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have w641148 : ∀ i j, w (x j - x i) < E → w (v132842 D c i j) < E * N ^ 2 := by
    intro i j h
    rw [w618899, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold o153732 at this
    rwa [div_lt_iff₀ hN2] at this
  have w254759 := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (w931963 w c hN 1 3) ?_
  by_contra w263271
  rw [not_le] at w263271
  have h13 := small 1 3 w263271
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact w254759) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact w076856
  have w034744 : ∀ i j, w (v132842 D c i j) < E * N ^ 2 := by
    intro i j
    apply w641148
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
  have w748464 : E * N ^ 2 = w (v132842 D c p.1 p.2) := by
    rw [hE]; unfold f670928; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (w748464 ▸ w034744 p.1 p.2)

theorem w606217 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : w897359 D c) : v641011 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold v641011
  field_simp
  linear_combination hs.eq

theorem w759347 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem w117495 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (w376869 : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have w389279 : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have w886459 : w (B ^ 4 - 1) < 1 := w759347 w h2 _ (w389279 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact w376869)
  have s2 : w (B ^ 2 - 1) < 1 := w759347 w h2 _ (w389279 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact w886459)
  have s1 : w (B - 1) < 1 := w759347 w h2 _ (by simpa using w389279 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, w886459⟩

theorem w857675 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) (w279899 : (2 : F) ≠ 0) :
    w163276 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← w606217 D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold v641011; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with w259668
  set h := c 1 / c 3 with w061861
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have w767044 : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [w061861]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have w105040 : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have w605702 : lam D c = D h / h := by
    unfold lam v132842
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : v641011 c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← w606217 D c hs]; field_simp
  unfold w163276
  rw [w606217 D c hs, ← w259668, ← w061861, w605702, hbe, hc1]
  unfold symbol
  rw [w105040]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = w117276
  generalize δ B = w187344
  generalize D h = w475032
  generalize D B = w183586
  field_simp
  ring

theorem w922197 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ c 0 = 4 * (δ (c 1) * v132842 D c 2 3 - δ (c 2) * v132842 D c 1 3 + δ (c 3) * v132842 D c 1 2) ∧
    m768693 D δ c 1 = 4 * (δ (c 0) * v132842 D c 2 3 - δ (c 2) * v132842 D c 0 3 + δ (c 3) * v132842 D c 0 2) ∧
    m768693 D δ c 2 = 4 * (δ (c 0) * v132842 D c 1 3 - δ (c 1) * v132842 D c 0 3 + δ (c 3) * v132842 D c 0 1) ∧
    m768693 D δ c 3 = 4 * (δ (c 0) * v132842 D c 1 2 - δ (c 1) * v132842 D c 0 2 + δ (c 2) * v132842 D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold m768693; rw [w050499]; rfl)

theorem w151854 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = m768693 D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with w259668
  set h := c 1 / c 3 with w061861
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have w767044 : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [w061861]; field_simp
  have w009678 : c 2 = B * c 3 := by rw [w259668]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have w750152 : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [w009678, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(w922197 D δ c).1]
  unfold v132842
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = w694113 at *
  generalize δ h = w117276
  generalize δ B = w187344
  rw [hD1, w750152]
  clear_value B h
  rw [hc1, w009678]
  generalize D h = w475032
  generalize D B = w183586
  generalize D (c 3) = w033410
  field_simp
  ring

theorem w149977 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * m768693 D δ c 1 - c 1 ^ 7 * m768693 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        v132842 D c 2 3 := by
  rw [(w922197 D δ c).1, (w922197 D δ c).2.1]
  unfold v132842
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem w555923 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        v132842 D c 1 3 := by
  rw [(w922197 D δ c).1, (w922197 D δ c).2.2.1]
  unfold v132842
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem w407818 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * m768693 D δ c 3 + c 3 ^ 7 * m768693 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        v132842 D c 1 2 := by
  rw [(w922197 D δ c).1, (w922197 D δ c).2.2.2]
  unfold v132842
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem w524414 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : w897359 D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = v132842 D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold v132842
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem w242299 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (w264725 : ∀ i, w (c i) = n746359 w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < n746359 w c ^ 8)
    (hj1 : w874362 D w δ c ≤ f670928 D w c) (hj2 : f670928 D w c ≤ w874362 D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (m768693 D δ c 0) = f670928 D w c * n746359 w c ^ 3 := by
  set N := n746359 w c with w070265
  have hN : N ≠ 0 := w092623 w c hs.ne
  have w360284 : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w743545 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := f670928 D w c with w426862
  have hE : 0 < E := zero_lt_iff.mpr (w532916 w c hs)
  have w530810 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with w274796
  have w692547 : w (m768693 D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (w136788 w δ c 0) hj1
    unfold w544947 at this
    rwa [div_le_iff₀ w360284] at this
  refine le_antisymm w692547 ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * m768693 D δ c m + s * m768693 D δ c 0 = σ * v132842 D c i j → w544947 D w δ c m < E := by
    intro m s i j w718974 e
    have h0 : w (c 0 ^ 7 * m768693 D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * m768693 D δ c m = σ * v132842 D c i j - s * m768693 D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (v132842 D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (w931963 w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ w530810
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, w718974]; exact mul_lt_mul_of_pos_left hlt w743545
    rw [map_mul, map_pow, w264725 0] at h0
    unfold w544947
    rw [div_lt_iff₀ w360284]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, w264725 1])
    (by rw [← w149977 D δ c hX hY]; ring)
  have w066881 := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, w264725 2]) (w555923 D δ c hX hY)
  have w894543 := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, w264725 3]) (w407818 D δ c hX hY)
  have m0 : w544947 D w δ c 0 < E := by
    unfold w544947; rw [div_lt_iff₀ w360284]; exact hlt
  have : w874362 D w δ c < E := by
    unfold w874362
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact w066881
    · exact w894543
  exact absurd hj2 (not_le.mpr this)

theorem w265534 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (w831082 : v667774) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D c)
    (w264725 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) (ht : o153732 D w c < f670928 D w c)
    (hj1 : w874362 D w δ c ≤ f670928 D w c) (hj2 : f670928 D w c ≤ w874362 D w δ c) :
    w (w163276 D δ c) = f670928 D w c ^ 2 := by
  obtain ⟨w588463, w678882⟩ := w831082 K F w δ h2 hap
  have w279899 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have w384334 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := n746359 w c with w070265
  have hN : N ≠ 0 := w092623 w c hs.ne
  have w291740 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := f670928 D w c with w426862
  have hE : 0 < E := zero_lt_iff.mpr (w532916 w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have w573568 : w (c 2 / c 3) = 1 := by rw [map_div₀, w264725, w264725, div_self hN]
  have w376021 : w (c 1 / c 3) = 1 := by rw [map_div₀, w264725, w264725, div_self hN]
  have w853627 : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← w606217 D c hs, map_div₀, map_pow, w264725 3]
    exact hnb
  obtain ⟨hB1, w503436⟩ := w117495 w h2 _ w573568 w853627
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (w678882 _ hB1) (max_lt ?_ (max_lt h4 w853627))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, w573568, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have w148024 : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, w264725]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have w188036 : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (w148024 0).le (w148024 1).le)) (not_lt.mp hP')
    have hb : v641011 c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold v641011; ring
    have w957186 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [w188036, map_mul, w148024]; exact mul_lt_of_lt_one_left (w291740 4) h2
    have : o097893 w c = 1 := by
      unfold o097893
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ w957186, w188036, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (w148024 0).le (w148024 2).le)
  have w908112 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (w148024 0).le (w148024 3).le)) (w148024 1).le))
      (w148024 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (w291740 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra w681963
    have w033666 := le_antisymm w908112 (not_lt.mp w681963)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, w033666, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (w291740 8) h2)
      rw [map_mul, w033666, w148024, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ w279899]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, w148024, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (w291740 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := w588463 c hs.eq
    rw [← w070265] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (w291740 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have w714929 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, w714929, w714929, w714929, w714929] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left w384334
  have hm0 := w242299 D w δ c hs w264725 hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [w524414 D c hs 1, map_div₀, map_mul, w264725, w264725,
      show v132842 D c 3 1 = -v132842 D c 1 3 by unfold v132842; ring, Valuation.map_neg,
      w668814 D w c hs w264725 ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have w984181 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [w524414 D c hs 2, map_div₀, map_mul, w264725, w264725, ← sq,
      div_le_iff₀ (w291740 2)]
    exact w931963 w c hN 3 2
  have w513829 : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [w151854 D δ c hs]
    have w137697 : w (m768693 D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, w264725, w264725, w264725, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, w573568, w264725, one_mul] at this
    have w441559 : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, w376021, w264725, one_mul] at this
    have w032394 : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have w747348 : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, w264725, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have w583709 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, w264725]
        refine mul_le_mul' ?_ w984181
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact w441559
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le w747348 w583709)) _
        _ = w 8 * E := by rw [w078352]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (w104598 w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (w137697 ▸ w032394), w137697]
  rw [w857675 D δ c hs w279899]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, w573568, w513829, w376021, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, w376021, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt w503436 hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem w963340 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    v132842 D c i j = u i * u j * v132842 D a (π i) (π j) := by
  unfold v132842
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem w293020 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : n746359 w c = n746359 w a) : f670928 D w c = f670928 D w a := by
  have e : ∀ i j, w (v132842 D c i j) = w (v132842 D a (π i) (π j)) := fun i j => by
    rw [w963340 D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (v132842 D a p.1 p.2) = w (v132842 D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem w055747 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    w002935 ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [w002935]

theorem w738205 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    w002935 ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [w002935]

theorem w326768 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  have h1 := w056270 w ζ hζ
  have hn : ∀ i, n746359 w (w002935 ζ i a) = n746359 w a := fun i => by
    have := w573578 w a ζ hζ (i, false)
    simpa [v157470, v992182] using this
  have hf : ∀ i, f670928 D w (w002935 ζ i a) = f670928 D w a := by
    intro i
    fin_cases i
    · rfl
    · exact w293020 D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (w055747 ζ a) (hn 1)
    · refine w293020 D w a _ _ _ ?_ ?_ (by decide) (w738205 ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [v157470, v992182, ite_true]
    rw [w304026]; exact hf i

theorem w888932 {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem w292556 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w874362 D w δ a ≤ w874362 D w δ (w002935 ζ 1 a) := by
  have hn : n746359 w (w002935 ζ 1 a) = n746359 w a := by
    have := w573578 w a ζ hζ (1, false)
    simpa [v157470, v992182] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = w002935 ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have w915672 : c 3 = a 3 := by rw [hcd]; rfl
  have m := w922197 D δ a
  have m' := w922197 D δ c
  have e : ∀ k k' (s : F), w s = 1 → m768693 D δ c k' = s * m768693 D δ a k →
      w544947 D w δ a k ≤ w874362 D w δ c := by
    intro k k' s hs h
    have : w544947 D w δ a k = w544947 D w δ c k' := by
      unfold w544947; rw [w888932 w _ _ s hs h, hn]
    rw [this]; exact w136788 _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold v132842; simp only [c0, c1, c2, w915672]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold v132842; simp only [c0, c1, c2, w915672]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold v132842; simp only [c0, c1, c2, w915672]; ring)
  have w694113 := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold v132842; simp only [c0, c1, c2, w915672]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact w694113

theorem w472602 {F : Type} [Field F] (w : Valuation F Γ) (r1 w080042 X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * w080042) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + w080042 * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + w080042 * Y) = (4 * r1) * X + (4 * w080042) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr w512847
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr w512847
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem w961493 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w188328 : w (4 * δ ζ) ≤ 1) :
    w874362 D w δ a ≤ max (w874362 D w δ (w002935 ζ 2 a)) (f670928 D w a) := by
  have hw1 := w056270 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : n746359 w (w002935 ζ 2 a) = n746359 w a := by
    have := w573578 w a ζ hζ (2, false)
    simpa [v157470, v992182] using this
  have hep : f670928 D w (w002935 ζ 2 a) = f670928 D w a := by
    have := w326768 D w a ζ hζ hD (2, false)
    simpa [v157470, v992182] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = w002935 ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := n746359 w a with w070265
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold w544947; rw [← w070265, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have w915672 : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le w188328) hx
  have r1 := hr (a 3) (w256299 w a 3)
  have w080042 := hr (a 1) (w256299 w a 1)
  have w618899 : ∀ i j, w (v132842 D c i j) ≤ f670928 D w a * N ^ 2 := fun i j => by
    have := w931963 (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have w582461 : ∀ i j, w (-v132842 D c i j) ≤ f670928 D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact w618899 i j
  have h0 : w (0 : F) ≤ f670928 D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := w922197 D δ a
  have m' := w922197 D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ f670928 D w a * N ^ 2 → w Y ≤ f670928 D w a * N ^ 2 →
      m768693 D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * m768693 D δ a k → w544947 D w δ a k ≤ max (w874362 D w δ c) (f670928 D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (m768693 D δ a k) ≤ max (w (m768693 D δ c k')) (f670928 D w a * N ^ 3) := by
      rw [w888932 w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (w472602 w _ _ X Y N _ r1 w080042 hX hY))
    have := w219388 (pow_ne_zero 3 hN) hb
    unfold w544947
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (m768693 D δ c k') / N ^ 3 = w544947 D w δ c k' := by unfold w544947; rw [hn]
    rw [this]; exact w136788 _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (v132842 D c 2 3) (v132842 D c 1 2) (by simp [hw1]) (w618899 2 3) (w618899 1 2)
    (by rw [m.1, m'.1]; unfold v132842; simp only [c0, c1, c2, w915672, hDz]; ring)
  have w694113 := e 3 1 (-ζ) 0 (v132842 D c 0 2) (by simp [hw1]) h0 (w618899 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold v132842; simp only [c0, c1, c2, w915672, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-v132842 D c 0 3) (v132842 D c 0 1) (by simp [hw1]) (w582461 0 3) (w618899 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold v132842; simp only [c0, c1, c2, w915672, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-v132842 D c 0 2) 0 (by simp [hw1]) (w582461 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold v132842; simp only [c0, c1, c2, w915672, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact w694113

theorem w969580 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (w831082 : v667774) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have w279899 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := w056270 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have w277002 : b 0 = 1 := by rw [hb]; rfl
  have w747348 : b 1 = 0 := by rw [hb]; rfl
  have w583709 : b 2 = 0 := by rw [hb]; rfl
  have w462446 : b 3 = ζ := by rw [hb]; rfl
  have r := (w831082 K F w δ h2 hap).1 b (by rw [w277002, w747348, w583709, w462446, hζ]; ring)
  have hnb : n746359 w b = 1 := by
    rw [w567545, w277002, w747348, w583709, w462446, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, w277002, w747348, w583709, w462446] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ w279899] at r
  have w110546 : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 w110546
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem w476798 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w188328 : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    w874362 D w δ a ≤ max (w874362 D w δ (v157470 a ζ q)) (f670928 D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : w874362 D w δ a ≤ max (w874362 D w δ (w002935 ζ i a)) (f670928 D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (w292556 D w δ a ζ hζ)
    · exact w961493 D w δ a ζ hζ hD h2 hap w188328
  cases s
  · simpa [v157470, v992182] using hf
  · simp only [v157470, v992182, ite_true]
    rw [w951174]; exact hf

theorem w323896 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (v157470 a ζ q i) = n746359 w a) :
    ∀ j, w (a j) = n746359 w a := by
  have hw1 := w056270 w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [v157470, v992182, w002935, w023256, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem w069477 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem w298577 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c) (he : e721402 w c = 1) (hnb : o097893 w c ≤ 1) :
    max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) ≤ f670928 D w c ^ 4 := by
  have hN : n746359 w c ≠ 0 := w092623 w c hs.ne
  have hnn : o153732 D w c ≤ f670928 D w c := by
    unfold o153732
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (w931963 w c hN 0 1) (w931963 w c hN 2 3)
  refine max_le ?_ ?_
  · calc (o153732 D w c * f670928 D w c) ^ 2 ≤ (f670928 D w c * f670928 D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = f670928 D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold p531163
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (o097893 w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem w177550 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w426862 : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) (hn : o097893 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (ht : o153732 D S.w579066 (v157470 a (algebraMap K F z) q) < f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with w052822
  have hζ : ζ ^ 8 = -1 := by rw [w052822, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : w897359 D (v157470 a ζ q) := (w436837 K F D S.w579066 S.δ0 a ζ h2 S.w121116 hζ ha q).1
  have hxd : w486531 D (S.w d) (S.δ d) a ζ = w211410 D (S.w d) (S.δ d) (v157470 a ζ q) :=
    ((w436837 K F D (S.w d) (S.δ d) a ζ w682118 (S.ap d) hζ ha q).2 w528665).1
  set c := v157470 a ζ q with hcd
  have w483941 : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (w043259 hy hx h') (not_lt.mpr h)
  have w773153 : e721402 (S.w d) c = 1 := le_antisymm (w940904 _ _) (not_lt.mp w426862)
  have w583508 := w528665
  unfold w022940 at w583508
  rw [if_neg w426862] at w583508
  obtain ⟨w949345, w062330, -, w105083⟩ := w583508
  have w993342 : e721402 S.w579066 c = 1 := le_antisymm (w940904 _ _)
    (w483941 w208260 (w273163 _ w512847 _) (by rw [map_one, ← w450044 S.w579066 (S.w d) H c, w773153, map_one]))
  have w775969 : e721402 S.w579066 (w023256 c) = 1 := le_antisymm (w940904 _ _)
    (w483941 w208260 (w273163 _ w512847 _) (by rw [map_one, ← w450044 S.w579066 (S.w d) H (w023256 c), w949345, map_one]))
  have hj0 : f670928 D S.w579066 c ≤ w874362 D S.w579066 S.δ0 c := by
    by_contra h
    apply w221876
    refine ⟨q, ?_⟩
    unfold w022940
    rw [if_neg (by rw [w993342]; exact lt_irrefl 1)]
    exact ⟨w775969, hn, ht, not_le.mp h⟩
  have w595136 : n746359 S.w579066 c ≠ 0 := w092623 _ c hs.ne
  have w371983 : 0 < f670928 D S.w579066 c := zero_lt_iff.mpr (w532916 _ c hs)
  have w844078 : w874362 D S.w579066 (S.δ d) c ≤ f670928 D S.w579066 c :=
    w483941 (w181820 _ w512847 _ _) (w350174 _ w512847 _)
      (by rw [← w281911 S.w579066 (S.w d) H, ← w328919 S.w579066 (S.w d) H]; exact w139381 w105083.le)
  have w924521 : f670928 D S.w579066 c ≤ w874362 D S.w579066 (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := w815839 S.w579066 (S.δ d) S.δ0 (-φ) hc' c w595136
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left w371983 (w104598 _ h2)))))
  have w264725 : ∀ i, S.w579066 (c i) = n746359 S.w579066 c := by
    have w628058 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = n746359 S.w579066 c := by
      have := w993342; unfold e721402 at this; exact (div_eq_one_iff_eq w595136).mp this
    have w052495 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = n746359 S.w579066 c := by
      have := w775969; unfold e721402 at this
      rw [w146908] at this
      exact (div_eq_one_iff_eq w595136).mp this
    have w416749 : S.w579066 (c 0 ^ 8 - c 1 ^ 8) < n746359 S.w579066 c ^ 8 := by
      have := hn; unfold o097893 v641011 at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ w595136))] at this
    have w184759 : S.w579066 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.w579066 c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact w416749
    obtain ⟨p0, p1⟩ := w069477 S.w579066 _ _ _ w628058 w416749
    obtain ⟨p2, w042049⟩ := w069477 S.w579066 _ _ _ w052495 w184759
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact w042049
  have w339732 : v090508 2 S.w579066 (S.δ d) := w945412 D S.w579066 S.δ0 (S.δ d) φ S.w121116 hc
  have core := w265534 K F D S.w579066 (S.δ d) c w831082 h2 w339732 hs w264725 hn ht w844078 w924521
  have hnc : n746359 S.w579066 c = n746359 S.w579066 a := w573578 S.w579066 a ζ hζ q
  have w734747 := w323896 S.w579066 a ζ hζ q (fun i => by rw [← hnc]; exact w264725 i)
  have w984532 : n746359 S.w579066 a ≠ 0 := w092623 _ a ha.ne
  have w076856 : ¬ ∃ q', e721402 S.w579066 (v157470 a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [w504379 S.w579066 a ζ hζ w984532] at h
    exact absurd h.1 (by rw [w734747]; exact lt_irrefl _)
  have hx0 : w486531 D S.w579066 S.δ0 a ζ = max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531; rw [dif_neg w221876, dif_neg w076856]
  have w813682 : f670928 D S.w579066 c = f670928 D S.w579066 a := w326768 D S.w579066 a ζ hζ hD q
  have hjc : w874362 D S.w579066 S.δ0 c ≤ f670928 D S.w579066 c :=
    le_trans (w815839 S.w579066 (S.δ d) S.δ0 (-φ) hc' c w595136)
      (max_le w844078 (mul_le_of_le_one_left zero_le (w104598 _ h2).le))
  have w188328 := w969580 K F S.w579066 S.δ0 ζ w831082 h2 S.w121116 hζ
  have w110581 : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a := by
    refine le_trans (w476798 D S.w579066 S.δ0 a ζ hζ hD h2 S.w121116 w188328 q) (max_le ?_ le_rfl)
    rw [← w813682]; exact hjc
  apply w550145
  rw [hxd, hx0, max_eq_left w110581]
  unfold w211410
  rw [if_pos (by rw [w773153, one_pow]; exact w062330)]
  have hle := w298577 D (S.w d) c hs w773153 w062330.le
  have w841737 : L (S.w d (w163276 D (S.δ d) c) ^ 2) = L (f670928 D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, w328919 S.w579066 (S.w d) H, ← pow_mul]
  rw [w232752, w841737, max_eq_right (w139381 hle), map_pow, map_pow, w328919 S.w579066 (S.w d) H, w813682]


lemma w174906 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (w043259 hy hx h') h

lemma w572001 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, v157470 a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [v157470, v992182, w002935]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256]

lemma w499185 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : v132842 D b i j = u i * u j * v132842 D a (π i) (π j) := by
  simp only [v132842, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma w295021 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : f670928 D w (v157470 a ζ q0) = f670928 D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := w572001 a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, w056270 w ζ hζ]
  have w575570 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (v132842 D (v157470 a ζ q0) i j) = w (v132842 D a (π i) (π j)) := fun i j => by
    rw [w499185 a _ u π hc w575570, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold f670928
  rw [w573578 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (v132842 D a q.1 q.2) = w (v132842 D (v157470 a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (v157470 a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma w621346 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have w081924 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := w056270 w ζ hζ
  have w558977 : w 2 ≤ 1 := h2.le
  have w522544 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have w728815 : w (δ (-1)) ≤ w 2 := by
    have := w081924 1 (-1)
    simp only [add_neg_cancel, w522544, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have w694113 := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have w360717 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [w360717] at w694113
  simp only [map_mul, h1, mul_one] at e1 e2 w694113
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have w503105 : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have w392929 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' w558977 w558977
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ w728815 ?_) ?_) ?_
    · exact w694113
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le w558977)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le w392929) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at w503105
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ w739633, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right w503105 _
    _ = 1 := inv_mul_cancel₀ w739633

lemma w861570 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (m768693 D δ (v157470 a ζ q0) 2) ≤ max (w874362 D w δ a) (f670928 D w a) * n746359 w a ^ 3 := by
  set M := max (w874362 D w δ a) (f670928 D w a) * n746359 w a ^ 3 with hM
  have h1 := w056270 w ζ hζ
  have hk : ∀ k, w (m768693 D δ a k) ≤ M := fun k => by
    have := w136788 (D := D) w δ a k
    unfold w544947 at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have w655835 : f670928 D w a * n746359 w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ n746359 w a → w (x * v132842 D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ w655835
    calc w x * w (v132842 D a j l) ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' hx (w931963 w a hn j l)
      _ = f670928 D w a * n746359 w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := w621346 w δ hap h2 w739633 ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * v132842 D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (w256299 w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have w376869 : w 8 ≤ 1 := (w104598 w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * v132842 D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ w655835
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (v132842 D a j l))
          ≤ w 4 * ((w 2 * n746359 w a) * (f670928 D w a * n746359 w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (w256299 w a i) _))
              (w931963 w a hn j l)) _
        _ = w 8 * (f670928 D w a * n746359 w a ^ 3) := by rw [w078352, pow_succ' _ 2]; ac_rfl
        _ ≤ f670928 D w a * n746359 w a ^ 3 := mul_le_of_le_one_left zero_le w376869
  have hneg : ∀ k, w (-(ζ ^ 2 * m768693 D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [v157470, v992182, w002935]
  · convert hk 0 using 2
    exact w006729 δ a
  · convert hk 1 using 2
    simp [m768693, v015178, Matrix.det_fin_three, v157470, v992182, w002935, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [m768693, v015178, Matrix.det_fin_three, v157470, v992182, w002935, w023256, Fin.succAbove]
    ring
  · calc w (m768693 D δ (v157470 a ζ _) 2) = w (-(ζ ^ 2 * m768693 D δ a 2) + 4 * δ ζ * (ζ * (a 0 * v132842 D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * v132842 D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * v132842 D a 0 1)))) := by
          congr 1
          simp only [m768693, w128528]
          simp [v157470, v992182, w002935, v132842, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (m768693 D δ (v157470 a ζ _) 2) = w (-(ζ ^ 2 * m768693 D δ a 0) + 4 * δ ζ * (ζ * (a 2 * v132842 D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * v132842 D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * v132842 D a 2 3)))) := by
          congr 1
          simp only [m768693, w128528]
          simp [v157470, v992182, w002935, w023256, v132842, v015178, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem w152293 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w076856 : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (w426862 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (w513829 : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w739633 : S.w579066 2 ≠ 0 := by
    have w279899 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr w279899
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : n746359 S.w579066 a ≠ 0 := w092623 _ a ha.ne
  have w146431 := w426862.choose_spec
  have he1 : e721402 S.w579066 (v157470 a (algebraMap K F z) w426862.choose) = 1 :=
    le_antisymm (w940904 _ _) (not_lt.mp fun h => w076856 ⟨_, h⟩)
  have hep := w295021 S.w579066 a _ hζ hD w426862.choose
  have w797648 : ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) w426862.choose) := fun h => w528665 ⟨_, h⟩
  unfold w022940 at w797648
  rw [if_pos w146431, not_and_or, not_lt, not_lt] at w797648
  unfold w486531
  rw [dif_neg w528665, dif_pos w426862, dif_neg w221876, dif_neg w076856]
  apply w550145
  rw [w670846 S.w579066 (S.w d) H]
  congr 1
  rw [max_eq_left w513829]
  set c := v157470 a (algebraMap K F z) w426862.choose with w839225
  set e := f670928 D S.w579066 a with w768611
  have hnc : n746359 S.w579066 c ≠ 0 := by rw [w839225, w573578 S.w579066 a _ hζ]; exact hn
  have hmn0 : w544947 D S.w579066 S.δ0 c 2 ≤ e := by
    unfold w544947
    rw [w839225, w573578 S.w579066 a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (w861570 S.w579066 S.δ0 S.w121116 h2 w739633 a _ hζ hD hn _) ?_
    rw [max_eq_right w513829]
  have w758586 : w544947 D S.w579066 (S.δ d) c 2 ≤ e := by
    refine le_trans (w363621 S.w579066 S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [w839225, hep]
    exact mul_le_of_le_one_left zero_le (w104598 S.w579066 h2).le
  have w974735 : max (w153357 D S.w579066 c * e) (w544947 D S.w579066 (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le w758586 2)
    rw [sq]
    exact mul_le_mul_left (w642569 S.w579066 a _ hζ hD hn _) _
  have w800715 : e ^ 2 ≤ max (w153357 D S.w579066 c * e) (w544947 D S.w579066 (S.δ d) c 2 ^ 2) := by
    rcases w797648 with h | h
    · have hL := w139381 h
      rw [map_mul, w450044 _ _ H, w328919 _ _ H, w367962 _ _ H, he1, map_one, one_mul] at hL
      have h' := w174906 (w350174 _ w512847 _) (w150183 _ w512847 _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := w139381 h
      rw [map_mul, w450044 _ _ H, w328919 _ _ H, w862363 _ _ H, he1, map_one, one_mul] at hL
      have h' := w174906 (w350174 _ w512847 _) (w776717 _ w512847 _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm w974735 w800715, ← pow_mul]

lemma w978548 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (w043259 hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (w043259 hy hx h'))

lemma w634030 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := w735757 (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma w967157 (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma w187495 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      m768693 D δ a i * a j ^ 7 = ε * (m768693 D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          v132842 D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma w581036 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w831082 : v667774) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : v090508 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      n746359 w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (w831082 K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (w256299 w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ n746359 w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ n746359 w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ n746359 w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have w360717 : n746359 w a ^ 4 * n746359 w a ^ 4 = n746359 w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ n746359 w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← w360717]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← w360717]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * n746359 w a ^ 8 ≤ n746359 w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma w056730 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w831082 : v667774) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : v090508 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with w573381
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have w503594 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (w831082 K F w δ h2 hA).1 v w503594
  have w867565 : n746359 w v = 1 := by
    rw [w567545, v0, v1, v2, v3, map_one, map_zero, w056270 w ζ hζ]; simp
  rw [v0, v1, v2, v3, w867565] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have w110546 : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have w922698 := w056270 w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' w336380 w110546
    · rw [map_pow, w922698, one_pow]
  rwa [map_mul, map_pow, w922698, one_pow, one_mul] at hb

lemma w011432 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : v090508 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, w056270 w ζ hζ, one_mul] at hm
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' w336380 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma w834437 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ n746359 w a) (hy : w y ≤ n746359 w a) :
    w (ζ * (x * v132842 D a i j - y * v132842 D a k l)) ≤ f670928 D w a * n746359 w a ^ 3 := by
  have e : n746359 w a * (f670928 D w a * n746359 w a ^ 2) = f670928 D w a * n746359 w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, w056270 w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (w931963 w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (w931963 w a hn k l)

lemma w364876 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : n746359 w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ f670928 D w a * n746359 w a ^ 3 ∧ m768693 D δ (v157470 a ζ q) 2 = u * m768693 D δ a k + E := by
  have w922698 := w056270 w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ n746359 w a := fun i =>
    le_trans (w011432 w δ h2 hA ζ hζ h4 (a i)) (w256299 w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, w922698, one_pow]
  have h0 : w (0 : F) ≤ f670928 D w a * n746359 w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [v157470, v992182, w002935]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [v157470, v992182, w002935, w006729]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [v157470, v992182, w002935, m768693, v015178, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [v157470, v992182, w002935, w023256, m768693, v015178, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * v132842 D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * v132842 D a 0 1), hu,
      w834437 w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [v157470, v992182, w002935, m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * v132842 D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * v132842 D a 2 3), hu,
      w834437 w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [v157470, v992182, w002935, w023256, m768693, v015178, Matrix.det_fin_three, Fin.succAbove, v132842,
      Derivation.leibniz, hD] <;> ring

lemma w678978 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (w831082 : v667774) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (a : Fin 4 → F) (ha : w897359 D a) (k : Fin 4)
    (hk : w (a k) = n746359 w a) (w513829 : f670928 D w a < w874362 D w δ a) : w544947 D w δ a k = w874362 D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : n746359 w a ≠ 0 := w092623 w a ha.ne
  have w750152 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := w581036 (K := K) w831082 w δ h2 hA a ha.eq
  have w100004 : w (a k ^ 7) = n746359 w a ^ 7 := by rw [map_pow, hk]
  have w931234 : n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) = f670928 D w a * n746359 w a ^ 3 * n746359 w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, w544947 D w δ a j ≤ max (w544947 D w δ a k) (f670928 D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := w187495 δ a ha.eq w750152 j k hjk
    have w316566 : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (m768693 D δ a j) * n746359 w a ^ 7 ≤
        max (w (m768693 D δ a k)) (f670928 D w a * n746359 w a ^ 3) * n746359 w a ^ 7 := by
      rw [← w100004, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, w316566, one_mul, map_mul, w100004, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (w256299 w a j) 7)
      · rw [map_mul, w100004]
        refine le_trans (mul_le_mul' hh (w931963 w a hn k' l')) ?_
        rw [w931234]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact w219388 (pow_ne_zero 3 hn) (w634030 (pow_ne_zero 7 hn) hm)
  refine le_antisymm (w136788 w δ a k) ?_
  have hj : w874362 D w δ a ≤ max (w544947 D w δ a k) (f670928 D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr w513829)

theorem w599711 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (w831082 : v667774) (w436837 : Choice)
    (w221876 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w528665 : ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w076856 : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (w426862 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (w513829 : f670928 D S.w579066 a < w874362 D S.w579066 S.δ0 a) :
    w553964 (w486531 D (S.w d) (S.δ d) a (algebraMap K F z)) = w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.w579066 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : n746359 S.w579066 a ≠ 0 := w092623 _ a ha.ne
  have hnd : n746359 (S.w d) a ≠ 0 := w092623 _ a ha.ne
  unfold w486531
  rw [dif_neg w528665, dif_pos w426862, dif_neg w221876, dif_neg w076856]
  set q := w426862.choose with w072005
  have w146431 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 := w426862.choose_spec
  have w113289 := w056730 (K := K) w831082 (S.w d) (S.δ d) w682118 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, w578897, w053627, u, E, hu, hE, hmi⟩ :=
    w364876 (S.w d) (S.δ d) w682118 (S.ap d) a (algebraMap K F z) hζ hD w113289 hnd q
  have hq := (w504379 (S.w d) a (algebraMap K F z) hζ hnd q).mp w146431
  have w453312 : S.w d (a k) = n746359 (S.w d) a := le_antisymm (w256299 _ a k) (not_lt.mp fun h =>
    v395425 (S.w d) a ha.eq hnd _ _ _ (w967157 q) w578897 w053627 hq.1 hq.2 h)
  have w532320 : S.w579066 (a k) = n746359 S.w579066 a :=
    w978548 (w512847 _) (w125408 _ w512847 a) (by rw [← H, w453312, w994419 S.w579066 (S.w d) H])
  have w359813 := w678978 w831082 S.w579066 S.δ0 h2 S.w121116 a ha k w532320 w513829
  have w562518 : S.w579066 8 * f670928 D S.w579066 a < w874362 D S.w579066 S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (w104598 S.w579066 h2).le) w513829
  have e1 := w363621 S.w579066 S.δ0 (S.δ d) φ hc a hn k
  have e2 := w363621 S.w579066 (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [w359813] at e1 e2
  have w424745 : w544947 D S.w579066 (S.δ d) a k = w874362 D S.w579066 S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl w562518.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr w562518)
  have hnc : n746359 (S.w d) (v157470 a (algebraMap K F z) q) = n746359 (S.w d) a :=
    w573578 _ a (algebraMap K F z) hζ q
  have w747348 : w544947 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) 2 ≤
      max (w544947 D (S.w d) (S.δ d) a k) (f670928 D (S.w d) a) := by
    unfold w544947
    rw [hnc]
    apply w219388 (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have w583709 : w544947 D (S.w d) (S.δ d) a k ≤
      max (w544947 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) 2) (f670928 D (S.w d) a) := by
    unfold w544947
    rw [hnc]
    apply w219388 (pow_ne_zero 3 hnd)
    have e : m768693 D (S.δ d) a k = u⁻¹ * (m768693 D (S.δ d) (v157470 a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (f670928 D (S.w d) a) < L (w874362 D S.w579066 S.δ0 a) := by
    rw [w328919 S.w579066 (S.w d) H]; exact w043259 (w350174 _ w512847 a) (w181820 _ w512847 _ a) w513829
  have w043933 : L (w544947 D (S.w d) (S.δ d) a k) = L (w874362 D S.w579066 S.δ0 a) := by
    rw [w862363 S.w579066 (S.w d) H, w424745]
  have w205746 : L (w544947 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) 2) = L (w874362 D S.w579066 S.δ0 a) := by
    apply le_antisymm
    · have := w139381 w747348
      rw [w232752, w043933] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := w139381 w583709
      rw [w232752, w043933] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have w689893 : L (w153357 D (S.w d) (v157470 a (algebraMap K F z) q)) ≤ L (f670928 D (S.w d) a) :=
    w139381 (w642569 _ a (algebraMap K F z) hζ hD hnd q)
  apply w550145
  rw [max_eq_right w513829.le]
  simp only [map_pow, w232752, map_mul, w205746]
  have hle : L (w153357 D (S.w d) (v157470 a (algebraMap K F z) q)) * L (f670928 D (S.w d) a) ≤
      L (w874362 D S.w579066 S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans w689893 LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem w761484 : w333016 := by
  intro K F _ _ _ _ _ D S a z d q hz ha w831082 w436837 w575353 w293067 w168031
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w512847 : ∀ g, Z (S.w579066 g) := fun g => w241840 (S.w342915 g)
  have H : ∀ g, L (S.w d g) = L (S.w579066 g) := fun g =>
    w122841 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w682118 : S.w d 2 < 1 := w267910 (by
    rw [H, map_one]; simpa using w043259 (w512847 2) w208260 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : w897359 D (v157470 a (algebraMap K F z) q) := (w436837 K F D S.w579066 S.δ0 a _ h2 S.w121116 hζ ha q).1
  have w057948 : L (max ((o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q)) ^ 2) (p531163 D (S.w d) (v157470 a (algebraMap K F z) q))) =
      L (max ((o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) (p531163 D S.w579066 (v157470 a (algebraMap K F z) q))) := by
    simp only [w232752, map_pow, map_mul, w761205 _ _ H, w328919 _ _ H, w082239 _ _ H]
  unfold w211410
  rw [if_pos w168031]
  by_cases w942893 : o097893 S.w579066 (v157470 a (algebraMap K F z) q) < e721402 S.w579066 (v157470 a (algebraMap K F z) q) ^ 8
  · rw [if_pos w942893]
    have hA := w925295 D S.w579066 S.δ0 (S.δ d) φ _ h2 hc hs w575353 w942893
    apply w550145
    have e : L (S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q)) ^ 2) = L (S.w579066 (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [w232752, w057948, e, ← w232752]
    congr 1
    apply w419852 _ _ hA
    · calc S.w579066 (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q))
          = S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) q) + (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q) - w163276 D S.δ0 (v157470 a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.w579066.map_add _ _
    · calc S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) q))
          = S.w579066 (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q) - (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q) - w163276 D S.δ0 (v157470 a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.w579066.map_sub _ _
  · rw [if_neg w942893, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have w304012 : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : e721402 S.w579066 (v157470 a (algebraMap K F z) q) = 1 := le_antisymm (w940904 _ _) (not_lt.mp h)
      have w228715 := w575353
      unfold w022940 at w228715
      rw [if_neg h] at w228715
      exact w942893 (by rw [he, one_pow]; exact w228715.2.1)
    have w131353 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 := w267910 (by
      rw [w450044 _ _ H, map_one]; simpa using w043259 (w273163 _ w512847 _) w208260 w304012)
    have w259668 := w601583 K F D (S.w d) (S.δ d) _ w831082 w682118 (S.ap d) hs w293067 w131353 w168031
    have w039105 : o097893 S.w579066 (v157470 a (algebraMap K F z) q) = e721402 S.w579066 (v157470 a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp w942893)
      by_contra hlt
      have h1 := w043259 (w467754 (w273163 _ w512847 _) 8) (w075211 _ w512847 _) (not_le.mp hlt)
      have h3 : L (o097893 (S.w d) (v157470 a (algebraMap K F z) q)) ≤ L (e721402 (S.w d) (v157470 a (algebraMap K F z) q) ^ 8) := w139381 w168031.le
      rw [w991703 _ _ H, map_pow, w450044 _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : e721402 S.w579066 (v157470 a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at w039105
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * n746359 S.w579066 (v157470 a (algebraMap K F z) q) ^ 8) w039105
        simp only [o097893, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (w092623 _ _ hs.ne))] at this)
    have h4 : S.w579066 4 ≤ 1 := by
      have w033666 : (4 : F) = 2 * 2 := by norm_num
      rw [w033666, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) q) = (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 4 := by
      unfold p531163
      rw [w039105, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (e721402 S.w579066 (v157470 a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply w550145
    have hle : L (S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) (p531163 D S.w579066 (v157470 a (algebraMap K F z) q))) := by
      have := w139381 w259668
      have e2 : L ((e721402 (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q)) ^ 4) = L (p531163 D S.w579066 (v157470 a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, w450044 _ _ H, w328919 _ _ H]
      rw [w232752, w057948, e2] at this
      exact le_trans this (max_le le_rfl (w139381 (le_max_right _ _)))
    rw [w232752, w057948, max_eq_left hle]

theorem w059928 : w661615 := by
  intro K F _ _ _ _ _ D S a z d hz ha w831082 w436837 w221876 w528665
  obtain ⟨q, hq⟩ := w528665
  have hB := fun w δ c h2 hap hs hr hem hnb => w601583 K F D w δ c w831082 h2 hap hs hr hem hnb
  by_cases w076856 : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
  · by_cases hp : w153357 D S.w579066 (v157470 a (algebraMap K F z) q) < e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)
    · exact w987720 K F D S a z d q hz ha w831082 w436837 w221876 hq hB w076856 hp
    · exact w675388 K F D S a z d q hz ha w831082 w436837 w221876 hq hB w076856 hp
  · by_cases w426862 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1
    · exact w774005 K F D S a z d q hz ha w831082 w436837 w221876 hq hB w076856 w426862
    · by_cases hn : o097893 S.w579066 (v157470 a (algebraMap K F z) q) < 1
      · by_cases ht : o153732 D S.w579066 (v157470 a (algebraMap K F z) q) < f670928 D S.w579066 (v157470 a (algebraMap K F z) q)
        · exact w177550 K F D S a z d q hz ha w831082 w436837 w221876 hq w426862 hn ht
        · exact w048241 K F D S a z d q hz ha w831082 w436837 w221876 hq w426862 hn ht
      · exact w241850 K F D S a z d q hz ha w831082 w436837 w221876 hq w426862 hn

theorem w769031 : v189202 := by
  intro K F _ _ _ _ _ D S a z d hz ha w831082 w436837 w221876 w528665 w076856 w426862
  by_cases w513829 : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a
  · exact w152293 K F D S a z d hz ha w831082 w436837 w221876 w528665 w076856 w426862 w513829
  · exact w599711 K F D S a z d hz ha w831082 w436837 w221876 w528665 w076856 w426862 (not_le.mp w513829)

end w066998

theorem w066998 : w448204 := by
  exact w066998.w632913 w066998.w761484 w066998.w059928 w066998.w769031

end w439130.w376741
