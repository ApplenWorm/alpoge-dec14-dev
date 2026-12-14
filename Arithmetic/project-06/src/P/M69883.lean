import P.M39165
import P.M59790

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959
open w439130.V.v801307 (specialize w363468 v861911 w094033)
open w439130.V.w618655 (v992012)
open w439130.V.w618655.v477383.w093826 (w942385 w586498)
open Fintype (card)

namespace w059584

theorem w688881 (hL : w155274) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : w505932 den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (w513829 : 0 ≤ J) : w505932 den num k' B' ρ J c z τ M where
  w630835 := ((hL F).2 B').2.2 B hB |>.trans h.w630835
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) w513829)⟩

end w059584

open w059584 in
theorem w094842 : w059584 := by
  intro hL G G' hG w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have w795580 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have w237745 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, w256465⟩ := w378697 n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', w348608, hk'⟩ := w256465 k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (w586498 hden hgg) (fun l => w586498 (hnum l) hgg) hr'
  have w401770 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have w048693 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have w578897 : k ≤ G^[0] g := by simp; omega
    have w169478 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.v707039 hn1 h0
    have w342257 : t ≤ G^[2] g := ht.trans (hG.1.v073861 hng)
    have w666504 : k * t ≤ G^[3] g := hG.1.v904578 (hG.1.up w578897 (by norm_num)) w342257
    have w313712 : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have w240220 : k * t + 1 ≤ G^[4] g := hG.1.v707039 w666504 w313712
    have w837709 : a ≤ G^[5] g := hG.1.v904578 (hG.1.up w578897 (by norm_num)) w240220
    have w703883 : n + g + k ≤ G^[2] g := hG.1.v707039 (hG.1.up hng (by norm_num)) (hG.1.up w578897 (by norm_num))
    have w182475 : n + g + k + κ ≤ G^[3] g := hG.1.v707039 w703883 (hG.1.up w169478 (by norm_num))
    have w092377 : n + g + k + κ + a ≤ G^[6] g := hG.1.v707039 (hG.1.up w182475 (by norm_num)) w837709
    have w391614 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.v073861 w092377
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.w188650 g; omega) (by norm_num)
    have w536068 : 2 * a ≤ G^[6] g := hG.1.v904578 htwo w837709
    have w622461 : g + 2 * a ≤ G^[7] g := hG.1.v707039 (hG.1.up h0 (by norm_num)) w536068
    have w578508 : g' ≤ G^[8] g := hG.1.v707039 w622461 w391614
    exact hG.le (hG.1.v073861 w578508) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w048693) w401770.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm w887369 => ?_⟩
  have w513829 : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.w630835)) w401770.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (w779849 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine w137697 F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (w688881 hL hP (le_max_left _ _) w048693 w513829.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp w729626 w594804
    exact w942385 (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (w795580 _ _) (fun l => w237745 l _ _) w594804 hτ
      (w887369 p s (lt_of_le_of_lt (le_max_left _ _) hp) w729626)) (le_max_right _ _)

end w439130.w906888.w487073.w451509
