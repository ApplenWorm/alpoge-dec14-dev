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

theorem v122109 : w426933 P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem v665726 : w426933 P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : w426933 P n f) (hg : w426933 P n g) : w426933 P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : w426933 P n f) : w426933 P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : w426933 P m f) (hg : w426933 P n g) : w426933 P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end w426933

variable (G : w067741 M) {P : ℤ → M.Sub Unit}

theorem w026440 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, w426933 P n (G.v688623 (f a))) :
    w426933 P n (G.v688623 (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => w426933 P n (G.v688623 g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.w249843]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.w817256, zero_smul]; exact w426933.v665726

theorem w976682 (a b : ℤ) : w615494 K a b 0 = 1 := by
  funext i; simp [w615494]

theorem w312727 (n : ℕ) : w615494 K (-1) 0 (n + 1) = w615494 K (-1) (-1) n + w615494 K (-1) (-1) (n + 1) := by
  funext i
  simp only [w615494, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem w676831 (n : ℕ) : w615494 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), w615494 K 1 1 a * w615494 K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [w615494, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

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
      refine (w026440 G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.w105532] at this

end w357961.w080701.w072085
