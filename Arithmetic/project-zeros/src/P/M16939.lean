module
public import P.M33961
public import P.M90576
public import P.M92882

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.w264258
open w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

structure w368370 (G : w067741 M) (P : ℤ → M.Sub Unit) (u w : M.tov747052.w775052) : Prop where
  anti : Antitone P
  w161648 : ∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.v494659 i).v945542 u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  w990237 : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def w429360 (G : w067741 M) (u : M.tov747052.w775052) (n : ℕ) : M.tov747052.w775052 :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.v688623 (w615494 K (-1) 0 p.1) * u * G.v688623 (w615494 K 1 0 p.2)

variable {G : w067741 M} {P : ℤ → M.Sub Unit} {u w : M.tov747052.w775052}

theorem w298332 (n : ℕ) (a b : ℤ) :
    G.π a * w429360 G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have w573381 : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [w429360, Finset.mul_sum, Finset.sum_mul, w100972, w573381, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [w615494]

namespace w368370
variable (h : w368370 G P u w)
include h

theorem w163763 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * w429360 G u n * G.π b = 0 := by
  rw [w298332]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem w316628 (n : ℕ) (j : ℤ) : (G.v494659 j).v945542 (w * w429360 G u n) ≤ G.v494659 (j - n) := by
  rw [v747052.Sub.w135733, ← v747052.Sub.w830938 (G.v494659 (j - n)), ← h.inv_mul, v747052.Sub.w135733, h.flag]
  refine v747052.Sub.w316784 w (v747052.Sub.w962122 fun p hp => ?_)
  calc _ = (((G.v494659 j).v945542 (G.v688623 (w615494 K 1 0 p.2))).v945542 u).v945542 (G.v688623 (w615494 K (-1) 0 p.1)) := by
          simp only [v747052.Sub.w135733]
    _ ≤ (P j).v945542 (G.v688623 (w615494 K (-1) 0 p.1)) :=
          h.flag j ▸ v747052.Sub.w316784 _ (v747052.Sub.w316784 _ (w606318 G _ j))
    _ ≤ P (j - p.1) := h.w161648 _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem w711035 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * w429360 G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine w041940 G ?_ hlt
    rw [w613999]
    exact (v747052.Sub.w316784 _ (G.w773080 le_rfl)).trans (h.w316628 n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine w355193 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.w990237 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.w163763 n (by omega), mul_zero]

private theorem v448656 {c : ℤ} {X : M.tov747052.w775052} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  w143452 G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.w990237 c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem w834683 (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.v448656 (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem w296386 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * w429360 G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.v448656 (X := w429360 G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.w163763 n (by omega)],
      h.w834683, ← mul_assoc, w298332, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * w429360 G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * w429360 G u n * G.π b := by
        rw [← w143452 G (b - n) fun d hd => by rw [mul_assoc, h.w711035 n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, w298332]

theorem w130503 (α : K) : ∃ f : M.tov747052.w775052,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.w775305 a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.w775305 a b hab.ne', h.up a b hab]
  · refine ⟨G.v688623 (fun i => α ^ (-i)) * u * G.v688623 (fun i => α ^ i), fun a b => ?_⟩
    rw [w100972]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem w264326 {f : K → M.tov747052.w775052}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have w683382 : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [w683382]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine w887587 G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact w355193 G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := w026292 G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.w296386 (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [w683382, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
end w368370

structure w960669 (G : w067741 M) (P : ℤ → M.Sub Unit) (U : ℕ → M.tov747052.w775052) (u : K → M.tov747052.w775052) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.v494659 i).v945542 (u 1) = P i
  w006465 : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, v149832 (P i) (G.v269580 i) T) → ∀ l, Stab (U l) T

theorem w214202 (G : w067741 M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.v269580 i))
    (k : ∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, w960669 G P U u := by
  obtain ⟨G', w112245, hlt⟩ := w763920 G anti c
  obtain ⟨u₀, hu⟩ := G.v378646 G'.π
  obtain ⟨w₀, hw⟩ := G'.v378646 G.π
  have h : w368370 G P u₀ w₀ :=
    { anti, w161648 := k
      flag := fun i => (w895897 hlt hu i).trans (w112245 i)
      mul_inv := w100699 (fun i => (hlt i).symm) hw hu
      inv_mul := w100699 hlt hu hw
      up := fun _ _ hab => w838190 hlt hu hab
      w990237 := fun _ _ hab => w446514 hlt hw hab
      diag := w114258 hlt hu }
  choose U hU using fun l : ℕ => G.v378646 fun j => G.π (j - l) * u₀
  choose f hf using h.w130503
  refine ⟨U, f, G.w061948 fun i => by simp [hU, h.diag],
    fun i l => G.w061948 fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.w264326 hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.w425475]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.w775305 _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from w887587 G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.w486888 T).2 fun i => by rw [w112245, hlt]; exact hS i
    refine G.w768415 fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end w357961.w080701.w264258
