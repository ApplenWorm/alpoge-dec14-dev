module
public import P.M95510
public import P.M93060
public import P.M56492
public import P.M22073
public import P.M51302
public import P.M44968
public import P.M15416
import P.M07387
import P.M11882

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w374367 {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) : w.v040221 P y = w.w420401 (w.w526876 P hP) y := by
  simp [v040221, w526876, hP]

theorem w608838 (P : Nat.Primes) (y z : w.W.M.F) : dist (w.v040221 P y) (w.v040221 P z) ≤ dist y z := by
  by_cases hP : P ∈ w.w467740
  · simp only [v040221, dif_pos hP]
    exact v166225.w586893 _ _ y z
  · simp only [v040221, dif_neg hP, dist_self]
    exact dist_nonneg

theorem w048352 (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.v040221 P (t • y) = t • w.v040221 P y := by
  by_cases hP : P ∈ w.w467740
  · simp only [v040221, dif_pos hP, v166225.w420401]
    exact w507421.w817772 _ t y
  · simp only [v040221, dif_neg hP]
    simp

theorem w978571 (P : Nat.Primes) (y : w.W.M.F) : w.v040221 P y.w219048 = (w.v040221 P y).w219048 := by
  by_cases hP : P ∈ w.w467740
  · simp only [v040221, dif_pos hP, v166225.w420401]
    exact w507421.w767305 _ y
  · simp only [v040221, dif_neg hP]
    exact w560912.w598705.symm

theorem w156057 (P : Nat.Primes) : w.v040221 P 0 = 0 := by
  by_cases hP : P ∈ w.w467740
  · simp only [v040221, dif_pos hP, v166225.w420401]
    have h0 := w507421.w817772 (w.res ⟨⟨P, w.ι P hP⟩, w.w564355 P hP⟩) 0 (0 : w.W.M.F)
    simpa only [w903466.v720974] using h0
  · simp only [v040221, dif_neg hP]

section w383377
variable {P : Nat.Primes} (hP : P ∈ w.w467740)
include hP

theorem w437036 (g : w328301) (y : w.W.M.F) : w.v040221 P (g • y) = g • w.v040221 P y := by
  rw [w058570.v050755, w058570.v050755, w.w374367 hP, w.w374367 hP]
  exact v166225.w925127 _ _ g y

theorem w136935 (g : w354531 v642603) (y : w.W.M.F) : w.v040221 P (w.W.v481252 g y) = (w.A.res P).v481252 g (w.v040221 P y) := by
  rw [w.w374367 hP, w.w374367 hP]
  exact v166225.w925127 _ _ g y

theorem w986725 (y : w.W.M.F) : (w.v040221 P y).v463997 = y.v463997 ∧ w225675 (w.v040221 P y) = w225675 y := by
  rw [w.w374367 hP]
  exact v166225.w194888 _ _ y

theorem w815911 {y : w.W.M.F} {R : ℕ} (h : w904492.w327685 y R) : w904492.w327685 (w.v040221 P y) R := by
  rw [w.w374367 hP]
  exact w507421.w584141 _ h

theorem w391139 (x : w142571 v642603) (hx : x.v818032) : w.v040221 P (w.W.F x) = (w.A.res P).F x := by
  rw [w.w374367 hP]
  exact v166225.w576876 _ _ x hx

theorem w936106 {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) : w.v040221 P (w851296 w.W Z) = w851296 (w.A.res P) Z := by
  exact w.w391139 hP _ (w080701.w437213 h)

theorem w772923 (I : Finset v642603) : w.v040221 P (w457746 w.W I) = w457746 (w.A.res P) I := by
  exact w.w391139 hP _ (w080701.w497121 I)

end w383377

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : w328301) : w.IsRat (g • y) R B := by
  rw [w058570.v050755]
  exact h.v481252 g

theorem v598649 : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem w284840 : (Fintype.card w.D : ℝ) ≤ w.w809109 := by
  exact w.w949725.w242273

theorem v462080 : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem v304463 : 1 ≤ Fintype.card w.D := w.v598649

section w913560
variable {ω : v052466} {S G : ℝ} (h : w.w913560 ω S G)
include h

theorem w913560.v886128 : w883580.w913560 ω S G := h.1

theorem w913560.w131364 : w.w231743 ω := h.2.1

theorem w913560.w490487 : w.w809109 ≤ S := by
  have h1 : (1 : ℝ) ≤ w.w809109 := le_trans (by norm_num) w.w949725.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem w913560.v728609 : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.w284840 h.w490487

theorem w913560.w870530 : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.w949725.hundred
  have hS : w.w809109 ^ 10 ≤ S := h.2.2
  have w376869 : (100 : ℝ) ^ 8 ≤ w.w809109 ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.w809109 ^ 2 ≤ S := by
    have : w.w809109 ^ 10 = w.w809109 ^ 8 * w.w809109 ^ 2 := by ring
    nlinarith [sq_nonneg w.w809109]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.w809109 ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  nlinarith

end w913560

section w323743
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : v052466} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem w323743.v886128 (h : w.w323743 ω S n q) : w883580.w323743 ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end w323743

theorem w597227 {ω : v052466} (hω : w.w231743 ω) (f : v921748 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (v921748 L), ∑ q ∈ T, f q * w.w866283 q ≤ B) (hK : 0 < K) :
    ω.w953472 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.w467740, f (w.w526876 P hP) < K := by
  classical
  have w579870 : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.v598649
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.w467740 then f (w.w526876 P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → v921748 L := fun P => w.w526876 P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : v921748 L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.w866283 (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.w866283, w526876]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.w866283 q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) w579870.le
  have hm := ω.w965994 g hg hK hsum
  refine v052466.w953472.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end w178017

end w883580.Field.v690086
