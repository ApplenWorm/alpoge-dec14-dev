import Mathlib
import P.M00518
import P.M84167
import P.M51974

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w017986

open Metric Finset

noncomputable section

variable {n : ℕ}

def w486024 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem w194636 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : w702151 0 (w486024 g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem w942154 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : w702151 1 (w486024 g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem w196536 (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, w702151 s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [w702151, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem w084971 {P : w558414 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : v232698 P S i k i' k' v1 v2) :
    (∀ s ∈ v195999 S i k i' k', P.e s = 0) ∨ ∃ w929030 : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ w351570 P i k i' k' X ∧ w929030 * X < u.im}.Finite ∧
      ({u | u ∈ w351570 P i k i' k' X ∧ w929030 * X < u.im}.ncard : ℝ) ≤ w929030 := by
  by_cases h0 : ∀ s ∈ v195999 S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, w162504⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ v195999 S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (w265309 P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero w162504
  have w122819 : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have w286148 : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases w122819 with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases w286148 with hp | hp
  · obtain ⟨C, hC⟩ := w099071.H.w466789 n P (v195999 S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ w351570 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          w626052 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → w358128 g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := w099071.H.w466789 n P (v195999 S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ w351570 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          w626052 g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → w358128 g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem v044035 {P : w558414 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : v232698 P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (w351570 P i k i' k' X).Finite ∧ ((w351570 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨w182288, T1, w005232⟩ := w920414 hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨w570065, w858042⟩ := w099071.H.w617000 n P
  obtain ⟨w929030, hCF⟩ : ∃ w929030 : ℝ, (∀ s ∈ v195999 S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ w351570 P i k i' k' X ∧ w929030 * X < u.im}.Finite ∧
      ({u | u ∈ w351570 P i k i' k' X ∧ w929030 * X < u.im}.ncard : ℝ) ≤ w929030 := by
    rcases w084971 hs with h | ⟨w929030, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨w929030, Or.inr h⟩
  have hK0 : 0 ≤ |w570065| + |w929030| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|w929030| + |w182288| * (|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have w437185 : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have w151080 : ∀ u ∈ w351570 P i k i' k' X, ∃ x : Fin 8 → ℤ, ((w702151 0 x).det : ℝ) ≤ X ∧
      ((w702151 1 x).det : ℝ) ≤ X ∧ w626052 (w702151 0 x) (P.β u i) (P.β u k) ∧
      w626052 (w702151 1 x) (P.β u i') (P.β u k') ∧ (i = k → w358128 (w702151 0 x)) ∧
      (i' = k' → w358128 (w702151 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨w486024 g g', ?_⟩
    rw [w194636, w942154]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! w224699 hxf using w151080
  have w287984 : T1 ≤ max (max ⌈(|w570065| + 1) * X ^ 2⌉₊ ⌈(|w929030| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have w038571 : (|w570065| + 1) * X ^ 2 ≤
      ((max (max ⌈(|w570065| + 1) * X ^ 2⌉₊ ⌈(|w929030| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have w008960 : (|w929030| + 1) * X ≤
      ((max (max ⌈(|w570065| + 1) * X ^ 2⌉₊ ⌈(|w929030| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have w803354 : ((max (max ⌈(|w570065| + 1) * X ^ 2⌉₊ ⌈(|w929030| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|w570065| + |w929030| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|w570065| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|w929030| + 1) * X by positivity)
    have w747348 := abs_nonneg w570065
    have w583709 := abs_nonneg w929030
    have w462446 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set w599387 : ℕ := max (max ⌈(|w570065| + 1) * X ^ 2⌉₊ ⌈(|w929030| + 1) * X⌉₊) (max T1 2) with w536135
  have w462571 : (w599387 : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (w599387 : ℝ) ^ (21 * (ε / 42)) ≤ ((|w570065| + |w929030| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) w803354 (by positivity)
      _ = (|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul w437185.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have w687235 : ∀ (Sub : Finset ℂ), (w182288 * (w599387 : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |w182288| * ((|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self w182288) (by positivity)).trans
      (mul_le_mul_of_nonneg_left w462571 (abs_nonneg _))
  have hsplit : (|w929030| + |w182288| * (|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |w929030| * X ^ ε + |w182288| * ((|w570065| + |w929030| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have w271764 : |w929030| ≤ |w929030| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply w047134
  intro w421579 w935674
  have hbound : ∀ u ∈ w421579, ∀ j, |(w224699 u j : ℝ)| ≤ (w599387 : ℝ) := by
    intro u hu j
    have hu' := w935674 hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := w196536 (w224699 u) j
    rw [← hab]
    have w240261 : |(w702151 s (w224699 u) a b : ℝ)| ≤ w570065 * X ^ 2 := by
      fin_cases s
      · exact w858042 X u (w702151 0 (w224699 u)) i k hX hu'.1 hm hd a b
      · exact w858042 X u (w702151 1 (w224699 u)) i' k' hX hu'.1 hm' hd' a b
    have : w570065 * X ^ 2 ≤ (|w570065| + 1) * X ^ 2 := by nlinarith [le_abs_self w570065]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ w421579 → ((∀ s ∈ v195999 S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (w599387 : ℝ)) → v724991 P S i k i' k' Sub w224699 w599387 := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (w935674 (hsub hu)).1, fun u hu => (hxf u (w935674 (hsub hu))).2.2.1,
      fun u hu => (hxf u (w935674 (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (w935674 (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (w935674 (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ v195999 S i k i' k', P.e s = 0
  · have hc := w005232 w599387 w421579 w224699 w287984 (mk w421579 (subset_refl _) (Or.inl hz)) (w258469 _ _ (by norm_num) _ _)
    have := w687235 w421579
    have : 0 ≤ |w929030| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨w549770, w165002⟩ := hF X hX
    have hl := w005232 w599387 (w421579.filter (fun u => u.im ≤ (w599387 : ℝ))) w224699 w287984
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (w258469 _ _ (by norm_num) _ _)
    have w687447 : ((w421579.filter (fun u => ¬ u.im ≤ (w599387 : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ w351570 P i k i' k' X ∧ w929030 * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨w935674 hu'.1, ?_⟩
      have h1 : w929030 * X ≤ (|w929030| + 1) * X := by nlinarith [le_abs_self w929030]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((w421579.filter (fun u => ¬ u.im ≤ (w599387 : ℝ))).card : ℝ) ≤ w929030 := by
      have := Set.ncard_le_ncard w687447 w549770
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) w165002
    have hu : w421579 ⊆ w421579.filter (fun u => u.im ≤ (w599387 : ℝ)) ∪ w421579.filter (fun u => ¬ u.im ≤ (w599387 : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (w599387 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have w858053 : (w421579.card : ℝ) ≤ ((w421579.filter (fun u => u.im ≤ (w599387 : ℝ))).card : ℝ) +
        ((w421579.filter (fun u => ¬ u.im ≤ (w599387 : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := w687235 w421579
    have := le_abs_self w929030
    linarith

end

end w099071.H.w017986

namespace w099071.H

theorem w290028 : w003379 := by
  intro n P S i k i' k' v1 v2 hc hI w360252 hv1 w599530 w507646 w416164 w291978 ε hε
  exact w017986.v044035 ⟨hc, hI, w360252, hv1, w599530, w507646, w416164, w291978⟩ ε hε

end w099071.H
