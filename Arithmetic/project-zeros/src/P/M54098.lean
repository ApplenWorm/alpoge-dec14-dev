module
public import P.M33961
public import P.M18542

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.w072085
variable {K : Type} [Field K] {M : w322504.{0} K}

def w426933 (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.tov747052.w775052) : Prop := ∀ j, (P j).v945542 f ≤ P (j - n)

namespace w426933
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.tov747052.w775052}

theorem mono (anti : Antitone P) (h : w426933 P m f) (hmn : m ≤ n) : w426933 P n f :=
  fun j => (h j).trans (anti (by omega))

theorem v122109 : w426933 P 0 1 := fun j => by rw [(P j).w830938, Nat.cast_zero, sub_zero]

theorem v665726 : w426933 P n 0 := fun j => (P j).w661116.trans_le bot_le

theorem add (hf : w426933 P n f) (hg : w426933 P n g) : w426933 P n (f + g) :=
  fun j => ((P j).w588601 f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : w426933 P n f) : w426933 P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : w426933 P m f) (hg : w426933 P n g) : w426933 P (m + n) (f * g) := fun j => by
  rw [(P j).w135733, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (v747052.Sub.w316784 f (hg j)).trans (hf (j - n))
end w426933

variable (G : w067741 M) {P : ℤ → M.Sub Unit}

theorem w026440 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, w426933 P n (G.v688623 (f a))) :
    w426933 P n (G.v688623 (∑ a ∈ s, f a)) := by
  have h0 : G.v688623 0 = 0 := by simpa using G.w817256 0 0
  exact Finset.sum_induction f (fun g => w426933 P n (G.v688623 g))
    (fun a b ha hb => G.w249843 a b ▸ ha.add hb) (h0 ▸ w426933.v665726) h

theorem w976682 (a b : ℤ) : w615494 K a b 0 = 1 :=
  funext fun i => by delta w615494; simp

theorem w312727 (n : ℕ) : w615494 K (-1) 0 (n + 1) = w615494 K (-1) (-1) n + w615494 K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta w615494
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem w676831 (n : ℕ) : w615494 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), w615494 K 1 1 a * w615494 K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta w615494
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem w538411 (anti : Antitone P) (h : ∀ n, w426933 P n (G.v688623 (w615494 K (-1) (-1) n))) (n : ℕ) :
    w426933 P n (G.v688623 (w615494 K (-1) 0 n)) := by
  cases n with
  | zero => rw [w976682, G.w181547]; exact w426933.v122109
  | succ n => rw [w312727, G.w249843]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem w073761 (h : ∀ n, w426933 P n (G.v688623 (w615494 K (-1) (-1) n))) (n : ℕ) :
    w426933 P n (G.v688623 (w615494 K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [w976682, G.w181547]; exact w426933.v122109
    | succ n =>
      rw [w676831, G.w817256]
      refine w426933.smul _ (w026440 G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.w105532] at this

end w357961.w080701.w072085
