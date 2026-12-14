module
public import P.M38826
public import P.M61922
public import P.M59847
public import P.M90789
public import P.M23836

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {sc : w816080}

theorem w178017.w362110 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    0 ≤ w530770 (w.v439092 P n a E) (w851296 (w.A.res P) Z) := by
  unfold w178017.v439092
  split_ifs with h
  · rw [← (w.core P).w740514 w512847, ((w.core P).w870966 _ _).1]
    exact w883580.Cone.w086207 (w.sys P h) ha hE ((w866599 w512847).w982659 w512847)
  · simp

theorem w178017.w514595.w949213 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a) {X : w131897 → ZMod q}
    (hX : w369767 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w104564 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have w773064 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 w768970 _
  have w046396 := J.hat
  have hτ := sc.w282656
  rw [div_le_iff₀ hq]
  have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
  push_cast at w773064 ⊢
  nlinarith

theorem w178017.w083655 {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : v052466) (h : ω.w953472 ε fun P => dist (w.A.w420401 P x) (w.A.w420401 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (w225675 x ^ 2 + w225675 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ w530770 x x' := by
  have hd := w.w761885 hx hx' hδ hS hS' hK ω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (w225675 x ^ 2 + w225675 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem w178017.w514595.w204845 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    {X : w131897 → ZMod q} (hX : w369767 X) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    sc.ω.w953472 sc.e fun P => dist (w.A.w420401 P (J.Y X)) (w.A.w420401 P (w851296 w.A.tow058570 Z)) ≤
      sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.w953472 sc.e _ := J.names X hX
  refine v052466.w953472.mono _ hN le_rfl ?_
  intro P hP hQ
  obtain ⟨E, hE⟩ := J.w949213 w hX hP
  have h1 := hQ E hE
  rw [w405871 P w512847]
  have hpos := w.w362110 P J.w321324 hE.w405995 w512847
  have w484146 : w225675 (w851296 (w.A.res P) Z) ^ 2 = H Z := w761826 w512847
  have hr : w225675 (w.A.w420401 P (J.Y X)) = w225675 (J.Y X) := v746865.w466093 P _
  have hnc : w225675 (w.v439092 P sc.n a E) ≤ w225675 (J.Y X) + sc.e := by
    have w631905 := dist_triangle (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) 0
    have w860464 : dist (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : w225675 (w.v439092 P sc.n a E) = dist (w.v439092 P sc.n a E) 0 := rfl
    have hr0 : w225675 (w.A.w420401 P (J.Y X)) = dist (w.A.w420401 P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist (w.v439092 P sc.n a E) (w851296 (w.A.res P) Z) ≤ √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105]
    have h0 := w603083 (w.v439092 P sc.n a E)
    nlinarith
  calc dist (w.A.w420401 P (J.Y X)) (w851296 (w.A.res P) Z)
      ≤ dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) + dist (w.v439092 P sc.n a E) (w851296 (w.A.res P) Z) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end w883580
