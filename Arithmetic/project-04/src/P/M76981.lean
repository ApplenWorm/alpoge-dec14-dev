module

public import P.M42219

@[expose] public section

namespace w357961.v810778.w545467
open Finset w933934 Classical
open Fintype (card)
noncomputable section

lemma w480762 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → w654877} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, w225675 D (f i) ≤ 2 ^ b) : w225675 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  refine (w645316 _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have : (card ι : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  rw [card_univ, nsmul_eq_mul, pow_add]
  gcongr

lemma w156575 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → w654877} (hb : ∀ i, w225675 D (f i) ≤ 2 ^ b) :
    w225675 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  refine (w493967 _ _).trans ((prod_le_prod₀ (fun i _ => w603083 _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma w186693 {D a b : ℕ} {u v : w654877} (hu : w225675 D u ≤ 2 ^ a) (w573381 : w225675 D v ≤ 2 ^ b) :
    w225675 D (u * v) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact w162205.trans (mul_le_mul hu w573381 (w603083 _ _) (by positivity))

lemma w917396 {D a : ℕ} {u v : w654877} (hu : w225675 D u ≤ 2 ^ a) (w573381 : w849728 v) : w225675 D (u * v) ≤ 2 ^ a :=
  w186693 (b := 0) hu (by simpa using w573381.w847700)

lemma w713432 {D a b : ℕ} {u : w654877} (hu : w225675 D u ≤ 2 ^ a) (h : a ≤ b) : w225675 D u ≤ 2 ^ b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)

lemma w383682 {D a : ℕ} {u : w654877} (hu : w849728 u) : w225675 D u ≤ 2 ^ a :=
  hu.w847700.trans (one_le_pow₀ one_le_two)

def v317341 (h : ℕ) : w654877 := w555256 (Finsupp.single 0 (h : ℤ))

lemma w185803 (h : ℕ) : w988864 0 1 (v317341 h) := w480177 fun j hj => by
  have := Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega

lemma w095301 {D : ℕ} (hD : 0 < D) (h : ℕ) : w225675 D (v317341 h) ≤ 2 ^ (h / D + 1) := by
  have e : v725453 (Finsupp.single 0 (h : ℤ)) = h := by
    rw [v725453, Finsupp.sum_single_index rfl, Int.natAbs_natCast]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [v317341, w439159, e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le

section line
variable {Γ w421579 O T w117843 w806123 : Type} [Fintype Γ] [Fintype w421579] {B : ℕ} (e : Fin B → (w421579 ≃ O × T))
  {Ll : Γ → w117843 → w421579 → w654877} {Lr : Γ → w806123 → w421579 → w654877} {w823596 : Fin B → Γ × O × O → T → T → w654877}

lemma w935827 (w : w654877) (xl : w117843) (w804753 : w806123) :
    w * v532100 e Ll Lr w823596 xl w804753 = v532100 e (fun γ x s => w * Ll γ x s) Lr w823596 xl w804753 := by
  simp only [v532100, mul_sum, mul_assoc]

lemma w296188 {i : ℕ} (e1 : ∀ γ x s, w988864 0 i (Ll γ x s)) (e2 : ∀ γ x s, w988864 0 i (Lr γ x s))
    (w694113 : ∀ j z a b, w988864 0 i (w823596 j z a b)) (xl : w117843) (w804753 : w806123) : w988864 0 i (v532100 e Ll Lr w823596 xl w804753) :=
  w988864.v078602 fun _ _ => w988864.v078602 fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (w988864.v227210 fun _ _ => w694113 _ _ _ _)

lemma w144410 {D m g : ℕ} (n1 : ∀ γ x s, w225675 D (Ll γ x s) ≤ 2 ^ m) (w570428 : ∀ γ x s, w225675 D (Lr γ x s) ≤ 2 ^ m)
    (w074350 : ∀ j z a b, w225675 D (w823596 j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card w421579 ≤ 2 ^ g) (xl : w117843) (w804753 : w806123) :
    w225675 D (v532100 e Ll Lr w823596 xl w804753) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have hs : card (Fin (B + 1) → w421579) ≤ 2 ^ (g * (B + 1)) := by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B + 1)
  refine w713432 (w480762 hΓ fun γ => w480762 hs fun sg =>
    w186693 (w186693 (n1 ..) (w570428 ..)) (w156575 fun c => w074350 ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line

section rw
variable {w196953 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma w628425 {Φ Φ' : Z → T → T → w654877} (H : w379601 w196953 h i k c Φ Φ') (r : Z' → Z) :
    w379601 w196953 h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((w379601.v586620 (m := 0) (A := Unit) (T' := Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => w849728.v122109.f670928) fun _ _ _ => by simp).v826170 (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma w422113 {f f' : Z → w654877} (H : w379601 w196953 h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    w379601 w196953 h i k c (fun z (a b : T) => f z * v777704 (a = b)) fun z a b => f' z * v777704 (a = b) :=
  ((w379601.v586620 (m := 0) (A := Unit) (T' := T) H (fun _ a b _ => v777704 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (w849728.v777704 _).f670928) fun _ _ _ => by simpa using w345654 _).v826170
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma w710063 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma w423101 (w196953 : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : w196953.ρ h i ≤ w196953.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

lemma w341364 {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, w217070 (2 * k₀ / 2 ^ s) (v777704 (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : w623087 s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, w217070 (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : w623087 s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, w217070 (2 * r / 2 ^ s) (v777704 (x = y) / 2) (A x y) := by
  obtain ⟨D₁, r₁, a₁, c₁⟩ := h₁
  obtain ⟨D₂, r₂, a₂, c₂⟩ := h₃
  have hr' : (k₀ : ℚ) + k₁ + 1 + k₂ ≤ r := by exact_mod_cast hr
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast w710063 D₁ D₂
    linarith
  · have h2 : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (k₁ : ℚ) + k₂ ≤ 2 ^ r := by linarith [(Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)]
    calc |D₁ x y + D₂ x y| ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁ + k₂) * 2 ^ (h + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by ring
  · have c := ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).v815015 _)).trans
      ((c₂ x y).v815015 _)).v815015 (-A₄ x y)
    have e : (2 * k₀ / 2 ^ s + 2 * k₁ / 2 ^ s + 1 / 2 ^ s + 2 * k₂ / 2 ^ s : ℚ) ≤ 2 * r / 2 ^ s := by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring

lemma w415100 {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, w217070 (2 * r / 2 ^ s) (v777704 (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (w464261 : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have acc' : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
  have h1 := w522606 A ha fun x y => (hc x y).mono (by
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ r * 2 ^ n := by positivity
    linarith)
  rw [hX, Nat.log_pow one_lt_two] at h1
  rw [hX, le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * 2 ^ Δ ≤ 2 ^ n * (R * (h + r + n + 9)) :=
    calc 2 ^ n * 2 ^ Δ ≤ A.rank * (h + 1 + r + n + 8) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 9) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 9) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
  exact w464261.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

end
end w357961.v810778.w545467
