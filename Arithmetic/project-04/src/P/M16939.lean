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
  rw [w429360, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [w100972, w615494, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace w368370
variable (h : w368370 G P u w)
include h

theorem w163763 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * w429360 G u n * G.π b = 0 := by
  rw [w298332]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem w316628 (n : ℕ) (j : ℤ) : (G.v494659 j).v945542 (w * w429360 G u n) ≤ G.v494659 (j - n) := by
  have le : (G.v494659 j).v945542 (w429360 G u n) ≤ P (j - n) := v747052.Sub.w962122 fun p hp => by
    rw [v747052.Sub.w135733, v747052.Sub.w135733]
    refine (v747052.Sub.w316784 _ ((v747052.Sub.w316784 _ (w606318 G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.w161648 p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [v747052.Sub.w135733]
  refine (v747052.Sub.w316784 w le).trans ?_
  rw [← h.flag, ← v747052.Sub.w135733, h.inv_mul, v747052.Sub.w830938]

theorem w711035 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * w429360 G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine w041940 G ?_ hab
    rw [w613999]
    exact (v747052.Sub.w316784 _ (G.w773080 le_rfl)).trans (h.w316628 n b)
  · rw [mul_assoc, ← mul_assoc]
    refine w355193 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.w990237 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.w163763 n (hab.trans_le hd), mul_zero]

theorem w296386 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have w822515 : ∀ c, G.π c * w429360 G u n * G.π b = G.π c * u * G.π (b - n) * (w * w429360 G u n * G.π b) := fun c => by
    rw [← w143452 G (b - n) fun d hd => by rw [mul_assoc, h.w711035 n hd, mul_zero]]
    calc G.π c * w429360 G u n * G.π b = G.π c * (u * w) * w429360 G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := w822515 (b - n)
  rw [h.diag, w298332, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← w298332, w822515, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem w130503 (α : K) : ∃ f : M.tov747052.w775052,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.w775305 a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.w775305 a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.v688623 (fun i => α ^ (-i)) * u * G.v688623 fun i => α ^ i, fun a b => ?_⟩
    rw [w100972]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem w264326 {f : K → M.tov747052.w775052}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine w887587 G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, w355193 G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [w026292 G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.w296386 n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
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
  obtain ⟨G', ge, lt⟩ := w763920 G anti c
  obtain ⟨u, hu⟩ := G.v378646 G'.π
  obtain ⟨w, hw⟩ := G'.v378646 G.π
  have h : w368370 G P u w := ⟨anti, k, fun i => (w895897 lt hu i).trans (ge i),
    w100699 (fun i => (lt i).symm) hw hu, w100699 lt hu hw, fun _ _ => w838190 lt hu,
    fun _ _ => w446514 lt hw, w114258 lt hu⟩
  choose f hf using h.w130503
  choose U hU using fun l : ℕ => G.v378646 fun j => G.π (j - l) * u
  refine ⟨U, f, G.w061948 fun j => ?_, fun i l => G.w061948 fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.w264326 hf, fun i => ?_, fun T hT hP l => G.w768415 fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.w775305 _ _ hj, G.w775305 i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, w887587 G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.w486888 T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end w357961.w080701.w264258
