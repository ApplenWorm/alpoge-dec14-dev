import Mathlib
import R.M97060
import R.M26590
import R.M29553
import R.M95754
import R.M10459
import R.M45780
import R.M16383

universe u

open AlgebraicGeometry CategoryTheory

namespace w947660

private theorem w532995 : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (w532995 l w h) (Nat.dvd_lcm_right _ _)

theorem w128782 (m w : ℕ) (hw : 1 ≤ w) (w554065 : w ≤ m) : w ∣ w495496 m :=
  w532995 _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem w459341 :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := w459341 n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem w854141 (m : ℕ) : 0 < w495496 m :=
  w459341 m 1 Nat.one_pos

private theorem w090048 {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | w713276
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp w713276
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem w781348 : w657123.{u} := by
  intro k hk hchar w298583 X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, w685989, w685989,
    w685989]
  exact @w458896 k _ _ _ (w574930 k p U.1) (I.ideal U) m (w495496 m)
    (w854141 m) (fun w hw1 w503105 => w128782 m w hw1 w503105) r t ht

theorem w571108 : w480867.{u} := by
  intro k hk hchar w298583 X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, w685989, w685989]
  exact @w364363 k _ _ _ (w574930 k p U.1) (I.ideal U) m (w495496 m)
    (w854141 m) (fun w hw1 w503105 => w128782 m w hw1 w503105) r hr j hj

theorem w084917 : w146369.{u} := by
  intro k hk hchar w298583 X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, w573642, w685989]
  exact @w633768 k _ _ _ (w574930 k p U.1) (I.ideal U) m
    (w495496 m) (w854141 m) (fun w hw1 w503105 => w128782 m w hw1 w503105) r hr i hi

theorem w290880 : w171594.{u} := by
  intro k hk hchar w298583 X p hsmooth hft I m hm hmax s hs
  have hC := w718269 k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := w094262 k p (w392226 k p I m s) hs
    have hB := w094262 k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have w644481 : w900427 I x ≤ (m : ℕ∞) := hmax.w916535 x
    have hx2 : x ∉ w185976 I (m + 1) := by
      rw [w995370]
      intro hcon
      have hle := le_trans hcon w644481
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : w185976 (w636749 k p (m - 1) I) ((m + 1) - (m - 1))
        = w185976 I (m + 1) := w556442 k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ w900427 (w636749 k p (m - 1) I) x) := by
      rw [← w995370]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine w090048 ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ w900427 (w392226 k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := w905012 k p (w392226 k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end w947660
