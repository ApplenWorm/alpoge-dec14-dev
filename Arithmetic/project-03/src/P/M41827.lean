module
public import P.M64160

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset
open scoped Pointwise Classical

private theorem w310675 {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ w903181 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem w486577 {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ v347419 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem w024784 {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + w903181 j A ⊆ w903181 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem w366835 {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * v347419 j A ⊆ v347419 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem w094665 {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(w903181 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem w739920 {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(v347419 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem w996095 {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (w903181 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem w650406 {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (v347419 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem w651942 {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    w903181 h A ⊆ w903181 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem w875951 {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    v347419 h A ⊆ v347419 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem w887825 {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ v347419 j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i

private theorem w325354 {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (w424931 : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro w937123
    have w354342 : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [w354342, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (w424931 j hj (by omega)).le

private theorem w630970 {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := w325354 (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have w133326 : (0 : ℝ) < h := by exact_mod_cast hh
  have w354342 : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε w133326.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn w354342).trans hfh)) (lt_irrefl _)

private theorem w693088 {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(w903181 h A) : ℝ) (#(v347419 h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have w143865 : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  obtain ⟨j, hj1, w937123, hjs⟩ := w630970 hn1 hε.le (fun j => (#(w903181 j A) : ℝ))
    (by exact_mod_cast card_le_card (w310675 A)) (by omega) hs
  obtain ⟨k, w578897, w407437, hkp⟩ := w630970 hn1 hε.le (fun j => (#(v347419 j A) : ℝ))
    (by exact_mod_cast card_le_card (w486577 A)) (by omega) hp
  have w462571 : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  have key := hN₀ F hd A (w903181 j A) (v347419 k A) (#A ^ h) hA (w996095 hA j) (w650406 hA k) h0
    (w887825 h0 k) w462571 ((w094665 A j).trans (Nat.pow_le_pow_right hA.card_pos w937123.le))
    ((w739920 A k).trans (Nat.pow_le_pow_right hA.card_pos w407437.le)) (hN.trans w462571)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have w767044 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul w143865.le]
    congr 1
    field_simp
  have w424931 : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add w143865, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + w903181 j A) : ℝ) ≤ #(w903181 (j + 1) A) := by
      exact_mod_cast card_le_card (w024784 A j)
    have : (#(w903181 (j + 1) A) : ℝ) ≤ #A * #(w903181 j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [w424931] at hjs
      linarith
    linarith
  · have hsub : (#(A * v347419 k A) : ℝ) ≤ #(v347419 (k + 1) A) := by
      exact_mod_cast card_le_card (w366835 A k)
    have : (#(v347419 (k + 1) A) : ℝ) ≤ #A * #(v347419 k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [w424931] at hkp
      linarith
    linarith

theorem w903923 : v152670 := by
  intro N₀ w882835 hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with w262948
  obtain ⟨ε', w171156⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [w171156, w262948]; positivity
  have w131525 : ε' ≤ 1 := by
    rw [w171156, w262948, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w667160 : ε' ≤ ε := w171156.le
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have w971728 : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast w971728
    have w767044 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, w171156, w262948]; field_simp
  set M : ℕ := N₀ d n' with w357003
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast w882835 d n'
  have w646646 : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(w903181 h A) : ℝ) (#(v347419 h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have w208766 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(w903181 h A) : ℝ) (#(v347419 h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (w996095 hA h).card_pos)
    rcases lt_or_ge #(A.erase 0) M with w740289 | w657095
    · have w571516 : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) w571516 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have w479880 : 1 ≤ #(A.erase 0) := (w882835 d n').trans w657095
      have hA' : (A.erase 0).Nonempty := card_pos.mp w479880
      have key := w693088 hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        w657095
      have hmono : max (#(w903181 h (A.erase 0)) : ℝ) (#(v347419 h (A.erase 0)) : ℝ) ≤
          max (#(w903181 h A) : ℝ) (#(v347419 h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (w651942 (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (w875951 (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have w354342 : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 w354342).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith

end w387988.w898504.w363232
