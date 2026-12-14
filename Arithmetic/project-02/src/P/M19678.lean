import P.M15797
import P.M13837
import P.M90030
import P.M81413

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379.w024080
open v476208
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem w262568 (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem w591974 {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  w749534.w938894 g h

private theorem w611142 {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have w376869 := w749534.w728065 g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem w771527 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w149225 (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem w296972 {C : w569116 A g} (hC : C.v225906) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.w658876) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.w658876 ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.w658876) = Finset.range (2 * g) \ C.w658876 := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem w047671 (w848280 : w899759) (w734324 : w848910) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : w569116 A g} {t : A} (ht : (small g : A) * t = 1) (w301836 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, w488775 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : w575226 1 Φ) (w412930 : Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, w488775 ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have w727006 := w848280 A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have w940935 : 6 ≤ s := hs ▸ (w611142 (by omega)).2.2
  have w425577 : 4 * g + 2 ≤ s := hs ▸ (w611142 (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, w488775 ν k y → k ≤ k' → w488775 ν k' y := fun y k k' h hk =>
    (w727006.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, w488775 ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact w591974 (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have w220495 : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), w488775 ν (2 * s) (b h • C.f h) := fun h _ =>
    (w727006.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := w727006.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    w220495
  have w044520 : w488775 ν (ex^[100 * g + 41] g) (C.v688623 b) := by
    have h2 := w727006.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := w771527 (by omega)
  have hdvd : 2 * g ∣ small g := by
    have w387345 : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [w387345]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have w666504 : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have w344415 := w611142 (g := g) (k := 100 * g + 41) (by omega)
  have w768391 : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have w740289 := w749534.w595182 g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (w149225 ν hν k) w301836 (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (w591974 (by omega))
  intro j hj
  have w721173 : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact w591974 (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : w488775 ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) w721173
  have := w734324 A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.v688623 b) (C.f j) Φ (by omega) (by omega)
    w666504 hν w768391 hΦ w412930 w044520 hz
  rwa [w262568, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem w455182 (w848280 : w899759) (w734324 : w848910)
    (w597970 : w893685) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : w569116 A g}
    (hC : C.v225906) (hC' : C'.v225906) {t : A} (ht : (small g : A) * t = 1) (w301836 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, w488775 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : w575226 1 Φ) (w412930 : Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.v463352 C' 1 Φ) {w : A} (hw : C.w635591 Φ C'.w658876 * w = 1) (w399085 : ν w ≤ 2) :
    ν C'.v511422 ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have w727006 := w848280 A ν hν
  have w279373 := w047671 w848280 w734324 ν hν hg ht w301836 b hb hf hΦ w412930
  have hs := w611142 (g := g) (k := 100 * g + 47) (by omega)
  have w686697 : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    w399085.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨w649911, w083319⟩ := w597970 A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw w686697 w279373
  rw [w262568] at w649911 w083319
  refine ⟨w083319.trans (pow_le_pow_right₀ (by norm_num) (w591974 (by omega))), fun j hj n hn => ?_⟩
  have w378092 := w611142 (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast w378092.2.1)
  have := (w727006.2.1 _ _ (w649911 j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact w591974 (by omega)

theorem w657228 (w848280 : w899759) (w734324 : w848910)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : w569116 A g}
    (hC : C.v225906) {t : A} (ht : (small g : A) * t = 1) (w301836 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, w488775 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : w575226 1 Φ) (w412930 : Φ (C.v688623 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.w635591 Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have w727006 := w848280 A ν hν
  have w279373 := w047671 w848280 w734324 ν hν hg ht w301836 b hb hf hΦ w412930
  have hs := w611142 (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.w658876) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := w296972 hC a.2
    have := (w727006.2.1 (ex^[100 * g + 47] g) _ (w279373 (Nat.nth (· ∉ C.w658876) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have w557112 := (w727006.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold w569116.w635591
  refine w557112.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact w591974 (by omega)

end Norms

end w439130.w705092.w541206.v228379.w024080
