import Mathlib
import P.M01719
import P.M72305
import P.M70814
import P.M70311
import P.M92771
import P.M65659
import P.M05344
import P.M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w211437

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma w304057 {l : ℂ} (Λ : v885827 l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.w646646]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma w711489 {l : ℂ} (Λ : v885827 l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := w733392.w556726.w527329 Λ.L1 (l + v150566 l / 3)
    have hns := w733392.w556726.w402317.w679171 Λ.L1 (v150566 l) hz
    rw [w733392.w556726.U.w777413 Λ.L1 l Λ.w924319] at hns
    have hx : w733392.w556726.U.w229205 Λ.L1 (v150566 l) z = l := by
      simp only [w733392.w556726.U.w229205, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [w651222, v150566] at he hd
    have hy : w733392.w556726.U.w904413 Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : w733392.w556726.U.w904413 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : w733392.w556726.U.w904413 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end w733392.w556726.w211437

namespace w733392.w556726.w211437

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma w245418 (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma w038945 (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (w651222 lF).map (algebraMap F ℂ) = w651222 l := by
  simp only [WeierstrassCurve.map, w651222, v150566, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma w148979 (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (w651222 l).toAffine.Point) (hT : T ≠ 0) (hx : w972207 T ∈ F) (hy : w733392.V.w281531 T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ w205635 : (w651222 lF).toAffine.Point, ((w972207 w205635 : F) : ℂ) = w972207 T ∧ n • w205635 = 0 ∧ w205635 ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := w038945 F lF hl
    have hF : (w651222 lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (w651222 lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((w651222 lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (w733392.V.w910061 lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact w245418 ((w651222 lF).baseChange ℂ) (w651222 l) hW x y _ h n hn

lemma w337785 (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (w691372 : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin w691372
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma w783025 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have w347094 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [w347094, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have w042049 : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) w042049)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma w851041 (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have w347094 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [w347094, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end w733392.w556726.w211437

namespace w733392.w556726.w211437

open Polynomial WeierstrassCurve.Affine w733392.V.w209449

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def v532899 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * v150566 l * x i + l)

def w649985 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * v150566 l * x i + l))

lemma w402568 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (v532899 s x l) ≤ X ^ 2 ∧ w (w649985 s x l) ≤ X ^ 3 := by
  have w966046 : 0 ≤ X := by linarith
  have w247127 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have w158765 : w (v150566 l) ≤ X := by
    unfold v150566
    rw [AbsoluteValue.map_neg]
    exact w991294 w hna w247127 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * v150566 l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine w991294 w hna (w991294 w hna ?_ ?_) (hl.trans hX2)
    · exact w591241 w hint 3 (w823450 w hxi 2)
    · exact (w695997 w (w591241 w hint 2 w158765) hxi w966046).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (w695997 w (w695997 w hxi (w272712 w hna hxi w247127) w966046) (w272712 w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨w201258 w hna hs _ _ (by positivity) hf', ?_⟩
  refine w201258 w hna hs _ _ (by positivity) fun i hi => ?_
  refine w991294 w hna (w591241 w hint 2 (hf i hi)) ?_
  exact (w695997 w (hx i hi) (hf' i hi) w966046).trans_eq (by ring)

lemma w271203 (w : AbsoluteValue F ℝ) (w083233 : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (v532899 s x l) ≤ N * (8 * X ^ 2) ∧ w (w649985 s x l) ≤ N * (16 * X ^ 3) := by
  have w966046 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (w097342 w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have w158765 : w (v150566 l) ≤ 2 * X := by
    unfold v150566
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * v150566 l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * v150566 l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * v150566 l * x i)
    rw [w142949 w w083233 3, map_mul, w142949 w w083233 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (v150566 l) * w (x i) ≤ (2 * X) * X := mul_le_mul w158765 hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have w087246 : w (x i - 1) ≤ 2 * X := by
      have := w827686 w (x i) 1
      rw [map_one] at this
      linarith
    have w105579 : w (x i - l) ≤ 2 * X := by
      have := w827686 w (x i) l
      linarith
    exact (w695997 w (w695997 w hxi w087246 w966046) w105579 (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * v150566 l * x i + l))
  rw [w142949 w w083233 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * v150566 l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) w966046
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure v667774 (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * v150566 l * t1 - 7 * t2

lemma w822129 (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma w895045 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : v667774 l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (w619250 l r i.succ) ≤ X ^ 3 := by
  have w966046 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have w555566 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have w247127 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have w158765 : w (v150566 l) ≤ X := by
    unfold v150566
    rw [AbsoluteValue.map_neg]
    exact w991294 w hna w247127 hl
  have w694113 : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact w158765.trans (hX2.trans w555566)
  have w033666 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (w272712 w hna (hl.trans hX2) (w591241 w hint 5 h1)).trans w555566
  have w574061 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine w272712 w hna ?_ (w591241 w hint 7 h2)
    have : w (-4 * v150566 l * t1) = w (4 * (v150566 l * t1)) := by
      rw [show (-4 : F) * v150566 l * t1 = -(4 * (v150566 l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact w591241 w hint 4 ((w695997 w w158765 h1 w966046).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    w783025 w hna (one_le_pow₀ hX) w694113 w033666 w574061 (w822129 r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans w555566)
  · show w (-(1 + l)) ≤ _
    exact (show w (v150566 l) ≤ X by exact w158765).trans (hX2.trans w555566)
  · exact w694113
  · exact w033666
  · exact w574061
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma w154358 (w : AbsoluteValue F ℝ) (w083233 : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : v667774 l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (w619250 l r i.succ) ≤ 220 * N * X ^ 3 := by
  have w966046 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have w555566 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have w158765 : w (v150566 l) ≤ 2 * X := by
    unfold v150566
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have w694113 : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact w158765
  have w033666 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := w827686 w l (5 * t1)
    rw [w142949 w w083233 5] at this
    linarith
  have w574061 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := w827686 w (-4 * v150566 l * t1) (7 * t2)
    rw [w142949 w w083233 7] at this
    have h4 : w (-4 * v150566 l * t1) = 4 * (w (v150566 l) * w t1) := by
      rw [show (-4 : F) * v150566 l * t1 = -(4 * (v150566 l * t1)) by ring, AbsoluteValue.map_neg,
        w142949 w w083233 4, map_mul]
    have p : w (v150566 l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul w158765 h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := w851041 w (w822129 r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have w619423 : X ≤ N * X ^ 3 := hX2.trans (w555566.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (v150566 l) ≤ 2 * X := w158765
    unfold v150566 at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end w733392.w556726.w211437

namespace w733392.w556726.w211437

open Polynomial WeierstrassCurve.Affine w733392.V.w209449 NumberField

noncomputable section

lemma w235503 {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma w845798 {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma w694033 : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have w428469 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr w428469
  exact le_of_lt (this.trans (by norm_num))

theorem w029010 (w986813 : w733392.w556726.U.w914023) : w733392.w556726.w891485.w406416 := by
  intro l Λ K1 _ _ ι l1 r w239942 hg
  obtain ⟨w308160, w935654⟩ := w711489 Λ
  have w257914 := w304057 Λ
  set w217210 := w733392.w556726.U.w711415 Λ.L1 Λ.L2 (v150566 l) (w651222 l) with w517777
  haveI : Finite w217210 := (w733392.w556726.w930639 l Λ.L1 Λ.L2 Λ.w924319 w257914).1
  have w472461 : v121985 l w217210 = Λ.N := w733392.w556726.w094474 l Λ.L1 Λ.L2 Λ.M Λ.w924319 Λ.w646646 Λ.hM1
  have w822889 : Λ.w249014 2 = g l w217210 := by
    have hb : Λ.w683382 2 = Λ.L2 := by simp [v885827.w683382]
    rw [v885827.w249014, hb]
    exact w733392.w556726.w648934 l Λ.L1 Λ.L2 Λ.w924319 w257914
  have hn : 0 < v121985 l w217210 := v456744 l w217210
  rw [w822889, w845798] at hg
  obtain ⟨w009678, hc1, hc0⟩ := w235503 _ _ _ _ _ _ hg
  have w683468 : IsAlgebraic ℚ l := by
    rw [← w239942]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have w721131 : ∀ T ∈ w571884 l w217210, IsIntegral ℚ (w972207 T) ∧ IsIntegral ℚ (w733392.V.w281531 T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have w517172 := w428246 l w217210 hT.1
      have hfo : addOrderOf (Point.some x y h : (w651222 l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, w517172⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := w986813 l w683468 x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := w972207 '' w571884 l w217210 ∪ w733392.V.w281531 '' w571884 l w217210 with hS
  have w704948 : S.Finite := ((w713356 l w217210).image _).union ((w713356 l w217210).image _)
  have w007513 : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (w721131 T hT).1
    · exact (w721131 T hT).2
  obtain ⟨F, hfd, w621429, w045178⟩ := w337785 K1 ι S w704948 w007513
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F w621429
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with w502639
  have w826719 : (lF : ℂ) = l := w239942
  have w702469 : lF ≠ 0 := by
    intro h; apply w308160; rw [← w826719, h]; rfl
  have w011314 : lF ≠ 1 := by
    intro h; apply w935654; rw [← w826719, h]; rfl
  let w943003 : (w651222 l).toAffine.Point → F := fun T =>
    @dite _ (w972207 T ∈ F) (Classical.propDecidable _) (fun h => ⟨w972207 T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ w571884 l w217210, ((w943003 T : F) : ℂ) = w972207 T := by
    intro T hT
    simp only [w943003]
    split
    · rfl
    · next h => exact absurd (w045178 (Or.inl ⟨T, hT, rfl⟩)) h
  have w557215 : ∀ T ∈ w571884 l w217210, ∃ w205635 : (w651222 lF).toAffine.Point,
      w972207 w205635 = w943003 T ∧ v121985 l w217210 • w205635 = 0 ∧ w205635 ≠ 0 := by
    intro T hT
    obtain ⟨w205635, h1, h2, h3⟩ := w148979 F lF w826719 T hT.2 (w045178 (Or.inl ⟨T, hT, rfl⟩))
      (w045178 (Or.inr ⟨T, hT, rfl⟩)) _ (w428246 l w217210 hT.1)
    exact ⟨w205635, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set w073782 : F := v532899 (w571884 l w217210) w943003 lF with w646124
  set w944076 : F := w649985 (w571884 l w217210) w943003 lF with w377633
  have w617162 := w713356 l w217210
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have w431898 : (w073782 : ℂ) = v379739 l w217210 := by
    rw [w646124, v532899, v379739, finsum_mem_eq_finite_toFinset_sum _ w617162,
      finsum_mem_eq_finite_toFinset_sum _ w617162, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [w946487]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, v150566]
    simp only [hA, hxF T hT, w826719]
  have w698290 : (w944076 : ℂ) = v405800 l w217210 := by
    rw [w377633, w649985, v405800, finsum_mem_eq_finite_toFinset_sum _ w617162,
      finsum_mem_eq_finite_toFinset_sum _ w617162, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [w946487, w117503]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, v150566]
    simp only [hA, hxF T hT, w826719]
  set w371417 : Fin 3 → F := fun i => φ (r i) with w461320
  have hR : v667774 lF w073782 w944076 w371417 := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, v150566]
      simp only [hA, w461320, hφ, w826719]
      have h := w009678
      simp only [v150566] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, v150566]
      simp only [hA, w461320, hφ, w826719, w431898]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, v150566]
      simp only [hA, w461320, hφ, w826719, w431898, w698290]
      have h := hc0
      simp only [v150566] at h
      linear_combination -h
  have w713276 : w619250 l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have w789047 := w733392.G.w003087 K1 F φ (Fin 9) (w619250 l1 r) w713276
  have w428092 : (fun i => φ (w619250 l1 r i)) = w619250 lF w371417 := by
    funext i
    fin_cases i <;> simp [w619250, w461320, w502639]
  rw [w428092] at w789047
  rw [← w789047, ← (w733392.G.w223337 K1 F φ l1), ← w472461]
  set N : ℕ := v121985 l w217210 with w902749
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => w619250 lF w371417 i.succ with hy
  have he : w619250 lF w371417 = w733392.G.w403893 y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [w733392.G.w403893, w619250]
    | succ j => simp [w733392.G.w403893, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have w595136 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr w595136
    set ι' := (v (N : F))⁻¹ with hι'
    have w637900 : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (w654919 v N)
    have hx : ∀ T ∈ w571884 l w217210, v (w943003 T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨w205635, h1, h2, h3⟩ := w557215 T hT
      have h := w006674 w733392.C.w215429 v w702469 w011314 hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ w637900)
    have w764872 : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w637900))
    obtain ⟨h1, h2⟩ := w402568 v.val (fun x y => v.add_le x y) (w654919 v) (w571884 l w217210) w617162 w943003 lF
      (m * ι' ^ 2) hX w764872 hx
    have := w895045 v.val (fun x y => v.add_le x y) (w654919 v) hR (m * ι' ^ 2) hX w764872 h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with w660390
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [w660390]; nlinarith
    have w764872 : v lF ≤ X := hlm.trans (by rw [w660390]; nlinarith)
    have hx : ∀ T ∈ w571884 l w217210, v (w943003 T) ≤ X := by
      intro T hT
      obtain ⟨w205635, h1, h2, h3⟩ := w557215 T hT
      have h := w001207 w733392.C.w674832 v w702469 w011314 hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((w571884 l w217210).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast w998435 l w217210
    obtain ⟨h1, h2⟩ := w271203 v.val (fun k => InfinitePlace.map_natCast v k) (w571884 l w217210) w617162
      w943003 lF N X hcard hX w764872 hx
    have := w154358 v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX w764872 h1 h2 i
    refine this.trans ?_
    rw [w660390, hc]
    have w078760 : 0 ≤ m ^ 3 := by positivity
    have w743545 : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := w733392.G.w008918 F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := w733392.G.w373690 F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have w579870 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have w846386 : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := w694033
  have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ w579870]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [w846386]; linarith) w579870.le
  nlinarith [hG, hm]

end

end w733392.w556726.w211437

namespace w733392.w556726

theorem w029010 (w986813 : w733392.w556726.U.w914023) : w733392.w556726.w891485.w406416 :=
  w733392.w556726.w211437.w029010 w986813

end w733392.w556726
