module
public import P.M95262

@[expose] public section

open Finset

namespace w357961.v810778
noncomputable section

abbrev w213904 := ℕ →₀ ℤ
abbrev w654877 := AddMonoidAlgebra ℤ w213904

def mono (i : ℕ) (p : SignType × ℤ) : w654877 := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def w555256 (e : w213904) : w654877 := AddMonoidAlgebra.single e 1

def v764731 (e : w213904) : ℤ := e.sum fun _ a => a
def v725453 (e : w213904) : ℕ := e.sum fun _ a => a.natAbs

def w225675 (D : ℕ) (w : w654877) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((v725453 e : ℝ) / D)

def w988864 (lo hi : ℕ) (w : w654877) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def w310899 (P : w213904 → Prop) (w : w654877) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-v764731 e) else 0
def ev (w : w654877) : ℚ := w310899 (fun _ => True) w

def w492065 (H : ℕ → ℕ) (i : ℕ) (e : w213904) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def w403448 (H : ℕ → ℕ) (i : ℕ) (w : w654877) : ℚ := w310899 (w492065 H i) w

def w217070 (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def w908819 (i : ℕ) (g' g : w654877) : Prop :=
  ∀ P : w213904 → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, w310899 P (L * g') = w310899 P (L * g)

def w160857 (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure w049791 where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev w599270 := Option Bool

open Classical in
structure w279396 (D i : ℕ) (p : w049791) (I : Prop) (g : w599270 → w654877) : Prop where
  f670928 : ∀ s, w988864 i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : w160857 (-p.b) (ev (g (some false)))
  div : w160857 p.ζ (ev (g (some true)))
  norm : ∀ s, w225675 D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  w975546 : 0 < D

def Frame.Flat (w196953 : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ w196953.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → w196953.H j = h
lemma Frame.Flat.v121055 {w196953 : Frame} {i i' h j j' : ℕ} (H : w196953.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    w196953.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' => hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def w049791.w077896 (p : w049791) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def w459961 {X Y : Type} (n : ℝ) (T : X → Y → w654877) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → w654877) (B : M → Y → w654877), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end w357961.v810778
