import P.M40798
import P.M69883

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize w363468 v861911 w094033)
open w439130.V.w618655 (v992012)
open Fintype (card)

namespace w434309

theorem w735927 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem w198533 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := w735927 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem w461747 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end w434309

open w434309 w439130.V.w618655.v477383.w093826 in
theorem w182511 : w434309 := by
  intro hL a G G' w424931 w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := w424931.1
  have hmono := hG.1
  have w795580 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have w237745 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, w225853⟩ := w378697 n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', w348608, hk'⟩ := w225853 k κ A
  set w648733 : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ w648733 := by omega
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') A A κ E w648733 Q r hσ hn hsize
    (w586498 hden (by omega)) (fun l => w586498 (hnum l) (by omega)) hr
  have h1 := w198533 hG g
  have h2 := w198533 hG (G g)
  have h3 := w198533 hG (G (G g))
  have h4 := w198533 hG (G (G (G g)))
  have h5 := w198533 hG (G (G (G (G g))))
  have w911673 := w198533 hG (G (G (G (G (G g)))))
  have h7 := w198533 hG (G (G (G (G (G (G g))))))
  have w376869 := w198533 hG (G (G (G (G (G (G (G g)))))))
  have w004267 := w198533 hG (G (G (G (G (G (G (G (G g))))))))
  have w342257 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have w427030 : A ≤ G (G (G g)) := (w461747 (by omega) w342257).trans (w735927 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have w175717 : E + k' ≤ G (G (G (G (G g)))) := w348608.trans (hmono hsum)
  have w253273 : w648733 ≤ G (G (G (G (G (G g))))) := by omega
  have w616420 : G w648733 ≤ G' g := by
    refine (hmono w253273).trans (le_trans ?_ (w424931.2 g))
    have w089285 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [w089285]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G w648733 := by positivity
  have w401770 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) w616420) w401770.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm w887369
  have w513829 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.w630835)) w401770.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (v896959.w779849 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine w137697 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (w906888.w487073.w451509.w059584.w688881 hL hP (le_max_left _ _) w616420 w513829.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp w729626 w594804
    exact w942385 (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (w795580 _ _) (fun l => w237745 l _ _) w594804 hτ
      (w887369 p s (lt_of_le_of_lt (le_max_left _ _) hp) w729626)) (le_max_right _ _)

end w439130.v274497
