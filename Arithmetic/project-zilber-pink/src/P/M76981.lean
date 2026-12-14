module
public import P.M42219
import P.M55494

@[expose] public section

namespace w357961.v810778.w545467
open Finset w933934 Classical
open Fintype (card)
noncomputable section

lemma w480762 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → w654877} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, w225675 D (f i) ≤ 2 ^ b) : w225675 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (w645316 _ _).trans (w243307 ha hb)

lemma w156575 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → w654877} (hb : ∀ i, w225675 D (f i) ≤ 2 ^ b) :
    w225675 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc w225675 D (∏ i, f i) ≤ ∏ i, w225675 D (f i) := w493967 _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => w603083 _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma w186693 {D a b : ℕ} {u v : w654877} (hu : w225675 D u ≤ 2 ^ a) (w573381 : w225675 D v ≤ 2 ^ b) :
    w225675 D (u * v) ≤ 2 ^ (a + b) := by
  exact v810778.w186693 hu w573381

lemma w917396 {D a : ℕ} {u v : w654877} (hu : w225675 D u ≤ 2 ^ a) (w573381 : w849728 v) : w225675 D (u * v) ≤ 2 ^ a := by
  exact w162205.trans (by simpa using mul_le_mul hu w573381.w847700 (w603083 _ _) (by positivity))

lemma w713432 {D a b : ℕ} {u : w654877} (hu : w225675 D u ≤ 2 ^ a) (h : a ≤ b) : w225675 D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma w383682 {D a : ℕ} {u : w654877} (hu : w849728 u) : w225675 D u ≤ 2 ^ a := by
  exact hu.w847700.trans (one_le_pow₀ (by norm_num))

def v317341 (h : ℕ) : w654877 := w555256 (Finsupp.single 0 (h : ℤ))

lemma w185803 (h : ℕ) : w988864 0 1 (v317341 h) := by
  refine w480177 fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma w095301 {D : ℕ} (hD : 0 < D) (h : ℕ) : w225675 D (v317341 h) ≤ 2 ^ (h / D + 1) := by
  have hl : v725453 (Finsupp.single 0 (h : ℤ)) = h := by simp [v725453, Finsupp.sum_single_index]
  rw [v317341, w439159, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ w421579 O T w117843 w806123 : Type} [Fintype Γ] [Fintype w421579] {B : ℕ} (e : Fin B → (w421579 ≃ O × T))
  {Ll : Γ → w117843 → w421579 → w654877} {Lr : Γ → w806123 → w421579 → w654877} {w823596 : Fin B → Γ × O × O → T → T → w654877}

lemma w935827 (w : w654877) (xl : w117843) (w804753 : w806123) :
    w * v532100 e Ll Lr w823596 xl w804753 = v532100 e (fun γ x s => w * Ll γ x s) Lr w823596 xl w804753 := by
  simp only [v532100, mul_sum, mul_assoc]

lemma w296188 {i : ℕ} (e1 : ∀ γ x s, w988864 0 i (Ll γ x s)) (e2 : ∀ γ x s, w988864 0 i (Lr γ x s))
    (w694113 : ∀ j z a b, w988864 0 i (w823596 j z a b)) (xl : w117843) (w804753 : w806123) : w988864 0 i (v532100 e Ll Lr w823596 xl w804753) := by
  exact w988864.v078602 fun γ _ => w988864.v078602 fun sg _ => (w988864.mul (e1 _ _ _) (e2 _ _ _)).mul (w988864.v227210 fun c _ => w694113 _ _ _ _)

lemma w144410 {D m g : ℕ} (n1 : ∀ γ x s, w225675 D (Ll γ x s) ≤ 2 ^ m) (w570428 : ∀ γ x s, w225675 D (Lr γ x s) ≤ 2 ^ m)
    (w074350 : ∀ j z a b, w225675 D (w823596 j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card w421579 ≤ 2 ^ g) (xl : w117843) (w804753 : w806123) :
    w225675 D (v532100 e Ll Lr w823596 xl w804753) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → w421579), w225675 D (Ll γ xl (sg 0) * Lr γ w804753 (sg (.last B)) *
      ∏ c, w823596 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (w186693 (w186693 (n1 _ _ _) (w570428 _ _ _)) (w156575 fun c => w074350 c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → w421579) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → w421579) = card w421579 ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := w421579)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (w480762 hΓ fun γ => w480762 hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {w196953 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma w628425 {Φ Φ' : Z → T → T → w654877} (H : w379601 w196953 h i k c Φ Φ') (r : Z' → Z) :
    w379601 w196953 h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.v586620 (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => w849728.v122109.f670928) fun _ _ _ => by simp
  exact (H'.v826170 (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma w422113 {f f' : Z → w654877} (H : w379601 w196953 h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    w379601 w196953 h i k c (fun z (a b : T) => f z * v777704 (a = b)) fun z a b => f' z * v777704 (a = b) := by
  have H' := H.v586620 (m := 0) (T' := T) (A := Unit) (fun _ a b _ => v777704 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (w849728.v777704 _).f670928) fun _ _ _ => by simpa using w345654 _
  exact (H'.v826170 (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma w710063 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma w423101 (w196953 : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : w196953.ρ h i ≤ w196953.ρ h j := by
  exact w196953.w826198 h hij

lemma w341364 {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, w217070 (2 * k₀ / 2 ^ s) (v777704 (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : w623087 s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, w217070 (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : w623087 s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, w217070 (2 * r / 2 ^ s) (v777704 (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast w710063 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).v815015 (D₁ x y))).trans
      ((hc₂ x y).v815015 (D₁ x y))
    have c' := c.v815015 (-A₄ x y)
    rw [show v777704 (x = y) / 2 + A₄ x y + -A₄ x y = v777704 (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma w415100 {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, w217070 (2 * r / 2 ^ s) (v777704 (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (w464261 : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, w217070 (1 / (16 * card X)) (v777704 (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := w522606 A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have w456038 : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA w456038
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast w464261
  push_cast at hg
  have w475049 := w456038.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at w475049
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := w475049
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end w357961.v810778.w545467
