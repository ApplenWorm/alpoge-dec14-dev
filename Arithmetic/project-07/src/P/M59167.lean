module

public import P.M72411

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w525921

open Polynomial w584400 Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def w168596 : L[X] := ∏ p ∈ s, (X - C (a p))

def w469924 (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def v736259 : L[X] := ∑ p ∈ s, C (w p) * w469924 s a p

def v902823 (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem w203761 : (w168596 s a).natDegree = s.card := by
  rw [w168596, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem w315445 : (w168596 s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem w117513 {p : α} (hp : p ∈ s) : (X - C (a p)) * w469924 s a p = w168596 s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem w767967 {p : α} (hp : p ∈ s) (c : L) : w077896 (C c * w469924 s a p) 1 s.card := by
  right
  have h1 : (w469924 s a p).natDegree = s.card - 1 := by
    rw [w469924, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (w469924 s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem w140600 : w077896 (v736259 s a w) 1 s.card :=
  w077896.v078602 _ _ fun _ hp => w767967 s a hp _

theorem w895436 (J : ℕ) : X ^ J * v736259 s a w =
    w168596 s a * ∑ i ∈ range J, C (v902823 s a w (J - 1 - i)) * X ^ i +
      v736259 s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * w469924 s a p) = w168596 s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * w469924 s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← w117513 s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * w469924 s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (v902823 s a w (J - 1 - i)) * X ^ i := by
    simp only [v902823, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [v736259, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, v736259]

theorem w364728 {F : L[X]} {J d n : ℕ} (h : w077896 F (J + d) n) : w077896 (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [w094677]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem w717148 (d : ℕ) (h : ∀ j, j + 1 < d → v902823 s a w j = 0) :
    w077896 (v736259 s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (w140600 s a w).mono (by omega) le_rfl
  have e := w895436 s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (v736259 s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases w140600 s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem w751422 (d : ℕ) (hF : w077896 (v736259 s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    v902823 s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (v902823 s a w (J - 1 - i)) * X ^ i
  have e := w895436 s a w J
  have w604799 : w077896 (w168596 s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (w364728 (hF.mono (by omega) le_rfl)).v121055 (w140600 s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases w604799 with h | h
    · exact mul_ne_zero (w315445 s a).ne_zero hG h
    · rw [natDegree_mul (w315445 s a).ne_zero hG, w203761] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end w525921
end w387988.w897473
