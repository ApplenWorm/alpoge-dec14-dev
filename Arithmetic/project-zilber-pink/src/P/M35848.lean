module
public import P.M37323
import P.M88747

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w110713
open w903466 w080701

section Weights
variable {n : ℕ} {σ : Type}
def w067306 (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem w409445 (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem w415159 (s t : σ → ℝ≥0) : w067306 n (s + t) = w067306 n s + w067306 n t := by
  funext q
  simp only [w067306, top, Pi.add_apply]
  split_ifs <;> simp
theorem w020014 : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [w409445]
theorem w193624 (κ : ℝ) : v296260 n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [v296260]
  | succ n => simp [v296260, w409445, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem w471425 [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (w067306 n s x : ℝ) * v376252 σ n κ x y * w067306 n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, w067306, w409445, v376252, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : w745122 W n) (E : w131897 → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem w571802 {U : W.M.Sub Unit} (hU : U ∈ W.v160903) : U ∈ W.M.w056596 W.v160903 Unit :=
  fun _ hε => ⟨U, v747052.v968609.gen hU, by rwa [w919496.w445792]⟩
omit [NeZero p] in
private theorem w663665 : w850409 W (0 : W.M.F) := fun t => by
  rw [w560912.w767154]
  split_ifs
  · exact w571802 W.w558743
  · exact w571802 W.w440099
omit [NeZero p] in
theorem w653574 (c : ℝ≥0) {Δ : Type} {Z : w131897 → Δ} (h : Loc Z) : w917305 W Z (w501155 W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [w501155, w903466.zero_smul']
      exact w663665 t
    · rw [w501155, w560912.w927538 hc]
      exact w571802 ⟨_, _, w437213 h, rfl⟩
  · rw [w501155, w027568, ← w851296, w700113 g h, hg]
omit [NeZero p] in
theorem w058290 {Δ : Type} (Z : w131897 → Δ) : w917305 W Z 0 := ⟨w663665, fun g _ => w834850 g⟩

variable (h : w216828 ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
include hE
theorem w483902 : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, w903466.zero_smul']
theorem w788702 (s t : σ → ℝ≥0) :
    w903466.w530770 (ζ E (w067306 n s)) (ζ E (w067306 n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, w471425]
theorem w394187 (a b c : σ × Fin n → ℝ≥0) :
    w903466.w530770 (ζ E a) (ζ E (b + c)) = w903466.w530770 (ζ E a) (ζ E b) + w903466.w530770 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem w394526 (α : σ) : ζ E (w067306 n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have w713276 : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [w067306, top, w713276]

variable {Δ : Type} {Z : w131897 → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem w621800 {u : W.M.F} (hu : w917305 W Z u) (c : σ × Fin n → ℝ≥0) :
    w903466.w225675 (ζ E c ⊞₂ u) ^ 2 = w903466.w225675 (ζ E c) ^ 2 + w903466.w225675 u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (w058290 Z)
  rwa [w483902 h hE, w903466.w360789] at this
theorem w175533 (hy : w917305 W Z y) (hy' : w917305 W Z y') (a b : σ × Fin n → ℝ≥0) :
    w903466.w530770 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = w903466.w530770 (ζ E a) (ζ E b) + w903466.w530770 y y' := by
  simp only [w903466.w530770]
  rw [w621800 h hE hi hy, w621800 h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem w056883 (hy : w917305 W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : w917305 W Z (0 : W.M.F) := w058290 Z
  have w342563 : ∀ c c' (u u' : W.M.F), w917305 W Z u → w917305 W Z u' →
      w903466.w530770 (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = w903466.w530770 (ζ E c) (ζ E c') + w903466.w530770 u u' :=
    fun c c' u u' hu hu' => w175533 h hE hi hu hu' c c'
  have hz := w483902 h hE
  have e₁ : w903466.w530770 (ζ E a ⊞₂ y) (ζ E b) = w903466.w530770 (ζ E a) (ζ E b) := by
    simpa [w903466.w360789, w903466.w087532] using w342563 a b y 0 hy h0
  have e₂ : w903466.w530770 (ζ E (a + b)) (ζ E a ⊞₂ y) = w903466.w530770 (ζ E (a + b)) (ζ E a) := by
    simpa [w903466.w360789, w903466.w468558] using w342563 (a + b) a 0 y h0 hy
  have e₃ : w903466.w530770 y (ζ E a ⊞₂ y) = w903466.w225675 y ^ 2 := by
    simpa [hz, w903466.w661912 0 y, w903466.w360789, w903466.w468558, w903466.w206583]
      using w342563 0 a y y hy hy
  have e₄ : w903466.w530770 y (ζ E b) = 0 := by
    simpa [hz, w903466.w661912 0 y, w903466.w360789, w903466.w468558, w903466.w087532]
      using w342563 0 b y 0 hy h0
  have hab := w394187 h hE (a + b) a b
  have hsq : w903466.w225675 (ζ E (a + b)) ^ 2 = w903466.w225675 (ζ E a) ^ 2 + w903466.w225675 (ζ E b) ^ 2 +
      2 * w903466.w530770 (ζ E a) (ζ E b) := by
    rw [← w903466.w206583, ← w903466.w206583, ← w903466.w206583, w394187 h hE, w903466.w044525 (ζ E (a + b)),
      w903466.w044525 (ζ E (a + b)), w394187 h hE, w394187 h hE, w903466.w044525 (ζ E b) (ζ E a)]
    ring
  have hw : w903466.w225675 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = w903466.w225675 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [w903466.w909958, w621800 h hE hi hy, w621800 h hE hi hy, e₁, hsq]
    ring
  apply w903466.w966426
  · exact ((pow_left_inj₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1 hw).le
  · rw [w621800 h hE hi hy]
    have i₁ := w903466.w828581 (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := w903466.w828581 y (ζ E a ⊞₂ y) (ζ E b)
    rw [w903466.w044525 (ζ E a ⊞₂ y ⊞₂ ζ E b), w903466.w044525 (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, w903466.w206583] at *
    linarith
end Family

section One
variable {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
include hE
theorem w883447 : w903466.w225675 (zeta ζ E) ^ 2 = n * κ := by
  rw [← w903466.w206583, show zeta ζ E = ζ (fun _ : Unit => E) (w067306 n 1) from rfl,
    w788702 h (w866054 hE)]
  simp
theorem w282421 : w903466.w225675 (zeta ζ E) = √(n * κ) := by
  rw [← w883447 h hE, Real.sqrt_sq (w903466.w603083 _)]
theorem w437983 (g : w354531) : g • zeta ζ E = zeta ζ (w205776 g E) := h.w163620 (fun _ : Unit => E) _ g (w866054 hE)
theorem w194690 {Δ : Type} {Z : w131897 → Δ} (w512847 : w704569 E Z) : w917305 W Z (zeta ζ E) := by
  refine ⟨h.w035550 (fun _ : Unit => E) _ (w866054 hE), fun g hg => ?_⟩
  rw [w437983 h hE]
  congr 1
  funext ω
  exact w512847 _ _ (congrFun hg ω)
theorem w847041 {Δ : Type} {Z : w131897 → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ w501155 W l Z = zeta ζ E ⊞₂ w501155 W l Z := h.w215577 E Z f _ hE hi w020014
theorem w489518 {E' : w131897 → ZMod (p ^ n)} (w745764 : w369767 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE w745764).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast w020014
    _ = l := mul_one _
theorem w214881 {Δ : Type} {Z : w131897 → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    w903466.w530770 (zeta ζ E) (w501155 W c (v908891 E Z)) = c * (n * κ₁) := by
  rw [show w501155 W c (v908891 E Z) = c • w501155 W 1 (v908891 E Z) by simp only [w501155, one_smul],
    w903466.w659468]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.w150208 E Z _ hE hi,
    w193624]
end One

section Two
theorem w644264 {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (w067306 n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, w415159, h.add E _ _ hE, w394526 h hE, w394526 h hE]
theorem w601045 {A B : w131897 → ZMod (p ^ n)} (hu : w369767 (v908891 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : w369767 fun ω α => (![A, B] : Fin 2 → w131897 → ZMod (p ^ n)) α ω := w644385.2 hu
  have hSB : w369767 fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → w131897 → ZMod (p ^ n)) α ω :=
    w644385.2 (w082672 hu)
  have w974735 : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → w131897 → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → w131897 → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.w381272 ![A, B] (w067306 n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [w974735] at this
  have l₁ := w644264 h hSB
  have l₂ := w644264 h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end w357961.w075803.w110713
