import P.M04705
import P.M44421
import P.M34170

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
open w357961.w560388 (w689164 w850890)
variable [v074912]

namespace w747823
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w511402 [Fintype ι] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i : Fin s)
    (F : v129527 (w080701.w702044 p) fun _ : ι => n) :
    ev (w080701.w702044 p) (w198376 ι κ Unit n s) (w197712 (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (v602423 (κ := κ) (φ := Unit) (s := s) p n F) = ev (w080701.w702044 p) (fun _ : ι => n) z F := by
  unfold v602423 ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [w197712, w300491.v254319, w704587, w482171, w198376]

theorem w098052 [Fintype ι] [Fintype κ] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ w591434 κ i, w197712 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      w197712 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : w704587 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      w704587 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | w825404 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [w591434, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [w704587, hl, le_trans hl hij]
    · rfl
  simp only [w197712, w300491.v254319, key]

theorem w325991 (k : ℕ) : (0 : ℝ) < v074912.sz k := by exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)

end w747823

open w747823 in
theorem w812492 : w747823 := by
  intro h1 w310858 hloc h2 w004267 w754179 ι κ _ _ n s k hι hκ w143865 hnk w859586 p _ z ρ pl g τ γ x N dp dq hρ hp hN w360284
    w350140 w328243 w374840 w604799 F hF
  by_contra w713276
  obtain ⟨i, hi, G, hG, w736210⟩ := w265788 p _ τ γ _ z s F hF w713276
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := w859586.le
  have hθ := w859586.pos
  have w560657 := w859586.count
  have w497353 := w246053 k s hk hsk
  have w442179 : (4 * k ^ 2 + 2 * k + 1) * k ≤ v074912.sz k := by
    have := v074912.w641148 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have w128625 : 0 < N := lt_of_lt_of_le (w325991 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have w935669 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set w491099 := w197712 (s := s) (k := k) n z ρ pl with hyv
  have w822322 := w004267 ι κ n s k hι hκ w143865 hnk w859586 p z ρ pl g τ γ x N w604799 (fun c => (hρ c).1) hp hN w360284
    i' (fun _ => G) (fun _ => hG)
  have w000881 : ev (w080701.w702044 p) (w198376 ι κ Unit n s) (w491099 (.inr (.inl L)))
      (∏ _a : Fin (w922812 k s (i' + 1) N), v602423 (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, w511402 z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ w736210
  have hE := w310858 p (w198376 ι κ Unit n s) N w491099 (.inr (.inl L)) (w864701 k s) (w120647 κ n x i')
    (∏ _a : Fin (w922812 k s (i' + 1) N), v602423 (κ := κ) (φ := Unit) (s := s) p n G) w000881 hθ
    (fun R hR => w822322 R
      (w938735 p _ (w591434 (ι := ι) (φ := Unit) κ i') w128625.le (w285062 hθ _) hR).1
      (w938735 p _ (w591434 (ι := ι) (φ := Unit) κ i') w128625.le (w047804 k s _) hR).2)
  have hL : (w689164.atom (w667447.t (.inr (.inl L)) Finset.univ (w864701 k s)) :
      w689164 (w667447 (w534253 ι κ Unit s) (w996845 ι s (w067630 ι n s k)))) = w922546 κ n L := by
    simp only [w922546, L, w123221 hs]
  rw [hL] at hE
  have w240611 := w754179 h1 hloc h2 ι κ n s k hι hκ w143865 hnk w859586 p z ρ pl x N dp dq hρ hp hN w360284
    w350140 w328243 w374840 i'
  have w088162 : w938566 p (w198376 ι κ Unit n s) N w491099 (w922546 κ n i') ≤ w938566 p (w198376 ι κ Unit n s) N w491099 (w922546 κ n L) := by
    have hsub : w591434 (ι := ι) (φ := Unit) κ i' ⊆ w591434 (ι := ι) (φ := Unit) κ L := by
      rw [show w591434 (ι := ι) (φ := Unit) κ L = Finset.univ from w123221 hs]; exact Finset.subset_univ _
    have hc := hloc p (w198376 ι κ Unit n s) (w491099 (.inr (.inl i'))) (w491099 (.inr (.inl L)))
      (w591434 (ι := ι) (φ := Unit) κ i') (w591434 (ι := ι) (φ := Unit) κ L) (w864701 k s * N)
      (fun l hl j _ => by rw [hyv, w098052 z ρ pl i' L w935669 l hl]) hsub
    exact Submodule.comap_mono hc
  have w821773 := h1 p (w198376 ι κ Unit n s) N w491099 (w922546 κ n L) (w922546 κ n i') (w120647 κ n x i')
  have w579418 := w821773.2.2.2.2.1 w088162
  have w631905 := w821773.2.2.2.2.2.1
  have hcard := w978341 (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (v973332 (w198376 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans w442179)).trans hN
  have hR := w250562 (p := p) (dep := w198376 ι κ Unit n s) (K := w080701.w702044 p) hθ w128625 hb
  have hD := w291665 p (w198376 ι κ Unit n s) w128625
  have w800715 : (w864701 k s / 2) ^ Fintype.card (v973332 (w198376 ι κ Unit n s)) ≤
      (Module.finrank (w080701.w702044 p) (w240864 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1 (w864701 k s * N)) : ℝ) /
        Module.finrank (w080701.w702044 p) (w461399 p (w198376 ι κ Unit n s) (w080701.w702044 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have w294697 : w769371 k s (i' : ℕ) / (v074912.sz k : ℝ) ≤ w769371 k s s / (v074912.sz k : ℝ) :=
    div_le_div_of_nonneg_right (w021271 (by simp only [i']; omega)) (w325991 k).le
  linarith

end w439130.w949381.w391179.Over
