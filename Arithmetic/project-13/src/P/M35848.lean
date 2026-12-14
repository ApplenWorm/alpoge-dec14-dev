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
  simp [top, Fin.ext_iff]
theorem w415159 (s t : σ → ℝ≥0) : w067306 n (s + t) = w067306 n s + w067306 n t := by
  funext q
  simp only [w067306, top, Pi.add_apply]
  split_ifs <;> simp
theorem w020014 : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [w409445]
theorem w193624 (κ : ℝ) : v296260 n κ (top n 1) = n * κ := by
  cases n <;> simp [v296260, w409445, apply_ite NNReal.toReal]
theorem w471425 [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (w067306 n s x : ℝ) * v376252 σ n κ x y * w067306 n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, w067306, w409445, apply_ite NNReal.toReal, v376252, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : w745122 W n) (E : w131897 → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem w653574 (c : ℝ≥0) {Δ : Type} {Z : w131897 → Δ} (h : Loc Z) : w917305 W Z (w501155 W c Z) :=
  ⟨(w808506 _).w927538 c fun t => w322504.w872098 (.gen ⟨_, t, w437213 h, rfl⟩),
    fun g hg => by rw [w848454 W g c h, hg]⟩
omit [NeZero p] in
theorem w058290 {Δ : Type} (Z : w131897 → Δ) : w917305 W Z 0 := ⟨(w808506 _).w767154, fun g _ => w834850 g⟩

variable (h : w216828 ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
include hE
theorem w483902 : ζ E 0 = 0 := by
  rw [← w903466.v720974 (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem w788702 (s t : σ → ℝ≥0) :
    w903466.w530770 (ζ E (w067306 n s)) (ζ E (w067306 n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, w471425]
theorem w394187 (a b c : σ × Fin n → ℝ≥0) :
    w903466.w530770 (ζ E a) (ζ E (b + c)) = w903466.w530770 (ζ E a) (ζ E b) + w903466.w530770 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem w394526 (α : σ) : ζ E (w067306 n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [w067306, top, this]

variable {Δ : Type} {Z : w131897 → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem w175533 (hy : w917305 W Z y) (hy' : w917305 W Z y') (a b : σ × Fin n → ℝ≥0) :
    w903466.w530770 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = w903466.w530770 (ζ E a) (ζ E b) + w903466.w530770 y y' := by
  have norm : ∀ a {y}, w917305 W Z y → w903466.w225675 (ζ E a ⊞₂ y) ^ 2 = w903466.w225675 (ζ E a) ^ 2 + w903466.w225675 y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (w058290 Z)
    rwa [w483902 h hE, w360789] at this
  rw [w903466.w530770, w903466.w530770, w903466.w530770, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem w056883 (hy : w917305 W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => w175533 h hE hi hy hy a
  have right := fun a b => w175533 h hE hi hy (w058290 Z) a b
  simp only [w360789, w087532, add_zero] at right
  have add := w394187 h hE (a + b) a b
  have sq : w903466.w225675 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = w903466.w225675 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [w909958, ← w206583, ← w206583 (_ ⊞₂ y), left, left, right, w206583 (ζ E (a + b)), h.add E a b hE,
      w909958, w206583]
    ring
  refine (w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← w206583, left, left, right, add]
  ring
end Family

section One
variable {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
include hE
theorem w883447 : w903466.w225675 (zeta ζ E) ^ 2 = n * κ := by
  simpa [w206583] using! w788702 h (E := fun _ : Unit => E) (w866054 hE) 1 1
theorem w282421 : w903466.w225675 (zeta ζ E) = √(n * κ) := by
  rw [← w883447 h hE, Real.sqrt_sq (w603083 _)]
theorem w437983 (g : w354531) : g • zeta ζ E = zeta ζ (w205776 g E) := h.w163620 _ _ g (w866054 hE)
theorem w194690 {Δ : Type} {Z : w131897 → Δ} (w512847 : w704569 E Z) : w917305 W Z (zeta ζ E) :=
  ⟨h.w035550 _ _ (w866054 hE), v050344.mono (fun g hg => by rw [w437983 h hE, hg]) w512847⟩
theorem w847041 {Δ : Type} {Z : w131897 → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ w501155 W l Z = zeta ζ E ⊞₂ w501155 W l Z := h.w215577 E Z f _ hE hi w020014
theorem w489518 {E' : w131897 → ZMod (p ^ n)} (w745764 : w369767 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE w745764).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w020014
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem w214881 {Δ : Type} {Z : w131897 → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    w903466.w530770 (zeta ζ E) (w501155 W c (v908891 E Z)) = c * (n * κ₁) := by
  have := h.w150208 E Z (fun q => top n 1 q.2) hE hi
  rw [w501155, one_smul, w193624] at this
  rw [w501155, w659468, ← this]
  rfl
end One

section Two
theorem w644264 {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (w067306 n 1) := by
  rw [← w394526 h hE, ← w394526 h hE, ← h.add E _ _ hE, ← w415159]
  congr 2
  funext α
  fin_cases α <;> simp
theorem w601045 {A B : w131897 → ZMod (p ^ n)} (hu : w369767 (v908891 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : w369767 fun ω α => ![A, B] α ω := w644385.2 hu
  have h₂ : w369767 fun ω α => ![fun ω => A ω + B ω, B] α ω := w644385.2 (w082672 hu)
  refine (w644264 h h₂).trans (Eq.trans ?_ (w644264 h h₁).symm)
  rw [← h.w381272 ![A, B] (w067306 n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end w357961.w075803.w110713
