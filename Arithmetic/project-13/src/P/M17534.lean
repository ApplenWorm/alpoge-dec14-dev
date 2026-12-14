import P.M76373
import P.M44421
import P.M34170
import P.M19009
import P.M95121
import P.M19802

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
open w357961.w560388 (w689164 w850890)
variable [v074912]

namespace w747823
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w511402 [Fintype ι] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : v129527 (w080701.w702044 p) fun _ : ι => n) :
    ev (w080701.w702044 p) (w198376 ι κ Unit n s) (w197712 (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (v602423 (κ := κ) (φ := Unit) (s := s) p n F) = ev (w080701.w702044 p) (fun _ : ι => n) z F := by
  unfold v602423 ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [w197712, w300491.v254319, w704587, w482171, w198376]

theorem w098052 [Fintype ι] [Fintype κ] (z : ι → v608917 p)
    (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i j : Fin s)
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

theorem w325991 (k : ℕ) : (0 : ℝ) < v074912.sz k := by
  exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)

end w747823

open w747823 in
theorem w812492 : w747823 := by
  intro h1 w310858 hloc h2 w004267 w754179 ι κ _ _ n s k hι hκ w143865 hnk w859586 p _ z ρ pl g τ γ x N dp dq hρ
      hp hN w360284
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
  have w088162 : w938566 p (w198376 ι κ Unit n s) N w491099 (w922546 κ n i') ≤
      w938566 p (w198376 ι κ Unit n s) N w491099 (w922546 κ n L) := by
    have hsub : w591434 (ι := ι) (φ := Unit) κ i' ⊆ w591434 (ι := ι) (φ := Unit) κ L := by
      rw [show w591434 (ι := ι) (φ := Unit) κ L = Finset.univ from w123221 hs]; exact
          Finset.subset_univ _
    have hc := hloc p (w198376 ι κ Unit n s) (w491099 (.inr (.inl i'))) (w491099 (.inr (.inl L)))
      (w591434 (ι := ι) (φ := Unit) κ i') (w591434 (ι := ι) (φ := Unit) κ L) (w864701 k s * N)
      (fun l hl j _ => by rw [hyv, w098052 z ρ pl i' L w935669 l hl]) hsub
    exact Submodule.comap_mono hc
  have w821773 := h1 p (w198376 ι κ Unit n s) N w491099 (w922546 κ n L) (w922546 κ n i') (w120647 κ n x i')
  have w579418 := w821773.2.2.2.2.1 w088162
  have w631905 := w821773.2.2.2.2.2.1
  have hcard := w978341 (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (v973332 (w198376 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans w442179)).trans hN
  have hR := w250562 (p := p) (dep := w198376 ι κ Unit n s) (K := w080701.w702044 p) hθ w128625 hb
  have hD := w291665 p (w198376 ι κ Unit n s) w128625
  have w800715 : (w864701 k s / 2) ^ Fintype.card (v973332 (w198376 ι κ Unit n s)) ≤
      (Module.finrank (w080701.w702044 p) (w240864 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1
          (w864701 k s * N)) : ℝ) /
        Module.finrank (w080701.w702044 p) (w461399 p (w198376 ι κ Unit n s) (w080701.w702044 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have w294697 : w769371 k s (i' : ℕ) / (v074912.sz k : ℝ) ≤ w769371 k s s / (v074912.sz k : ℝ) :=
    div_le_div_of_nonneg_right (w021271 (by simp only [i']; omega)) (w325991 k).le
  linarith

end w439130.w949381.w391179.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
  w304296 v896959
open w357961.w560388 (w689164 w850890)
variable [v074912]

namespace w253373

variable {F : Type} [Field F] [NumberField F]

theorem w337652 (a : ℤ) : w168457 (a : 𝓞 F) = v023688 a := by
  unfold w168457 v023688
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem w214858 : w168457 (0 : 𝓞 F) = 0 := by
  have h := w337652 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, w977345]

theorem w089596 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    w168457 (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : w168457 (a : 𝓞 F) = v023688 (a : ℤ) := by rw [← w337652 (F := F), Int.cast_natCast]
  rw [e]; exact w536627 k h

theorem w382688 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (w513829 : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end w253373

open w253373 in
theorem w028066 : w253373 := by
  intro w864800 F _ _ ι κ _ _ n s k c1 c2 w915672 w905775 w859586 Q J pl w g τ γ M q y e ρ x w513829 hτ hw w446436 hρ w294486 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨w142965, w441559, w176982, hL⟩ := w283887 w859586 hk
  have w157310 : (0:ℝ) < v074912.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (v074912.sz k : ℝ) ≤ J := by exact_mod_cast w513829
  have w307765 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have w555993 : (v074912.sz k : ℝ) ≤ J := by nlinarith
  have w281186 : (0:ℝ) < J := by linarith
  have w632629 : (0:ℝ) ≤ J := w281186.le
  have he1 : 1 / (v074912.sz k : ℝ) ≤ w164545 k / k := by
    have : 1 / (v074912.sz k : ℝ) ≤ 2 / (v074912.sz k : ℝ) := by gcongr; norm_num
    linarith
  have w314511 : ((Q:ℝ) + 1) * (v074912.sz k : ℝ) ≤ (((Q + 1) * v074912.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * v074912.sz k : ℕ) : ℝ) := by nlinarith
  have w332728 : 0 < (Q + 1) * v074912.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := v074912.w641148 k; omega)
  have w551961 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have w266924 : ∀ m, 1 / (v074912.sz k : ℝ) ≤ (w754010 x m : ℝ) := fun m => by linarith [(hA2 m).1, w551961 m]
  have htT : ∀ l, 1 / (v074912.sz k : ℝ) ≤ (w029735 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (v074912.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one w157310]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact w266924 m
    · exact h1
    · exact h1
    · exact w266924 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (w067630 ι n s k + 1)) m, ((gp m : ℕ)) ≤ w889255 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have w240261 : ∀ l, (Q:ℝ) * (w168457 (y l) - e l * Real.log q) ≤ J := fun l =>
    w382688 w307765 hQQ' w632629 (w446436 l).2
  have w333658 : ∀ l : w534253 ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((w029735 (κ := κ) x l : ℝ) - 1 / (v074912.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) w632629
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * w168457 a ≤ J → (Q:ℝ) * (w168457 a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have w475613 : (Q:ℝ) * w168457 (0 : 𝓞 F) ≤ J := by rw [w214858, mul_zero]; exact w632629
  have w083233 : ∀ a : ℕ, a ≤ w889255 (Fintype.card ι) n k s → (Q:ℝ) * w168457 (a : 𝓞 F) ≤ J := fun a ha =>
    v873229 w307765 (w089596 k ha) hL w176982 w157310 hJ'
  have w618899 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (w446436 (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 w632629
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((w180196 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((w029735 (κ := κ) x l : ℝ) - 1 / (v074912.sz k : ℝ)) * J ∧
      (Q : ℝ) * (w168457 (w825281 (s := s) (k := k) n y ρ pl v l) -
        ((w180196 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨v799560 w632629 (w446436 m).1 (hA2 m).1 he1, w240261 m⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨v150566 NNReal.coe_one w632629 (w618899 j) w142965, w240261 (pl j)⟩
    · by_cases hji : j ≤ i
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have w000881 : w180196 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [w573381, w000881]; exact ⟨v799560 w632629 (w446436 m).1 (hA2 m).1 he1, w240261 m⟩
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have w000881 : w180196 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [w573381, w000881]; exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ (w083233 _ (hgp gp m))⟩
    · exact ⟨w333658 _, hs0 _ (v310244 w307765 (w864800 F ι k _ (w889255 (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        w332728 (hgp gp) (hρ c)) w314511 w142965 hL w176982 hJ')⟩
    · exact ⟨w333658 _, hs0 _ (w083233 _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [w573381]; exact ⟨w333658 _, hs0 _ (w083233 _ (hgp gp m))⟩
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [w573381]; exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
  · intro v w573381
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (w573381 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change w980071 κ x i l = w029735 (κ := κ) x l ∨
      (w980071 κ x i l = 0 ∧ w825281 (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold w980071
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [w591434]) hl
      · exact absurd (by simp [w591434]) hl
      · exact absurd (by simp [w591434]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [w591434, h])
        exact ite_eq_right hji
      · exact absurd (by simp [w591434]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * w370835 (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (v074912.sz k : ℝ)) * J
    obtain ⟨-, w777156, w976717⟩ := hw i i.2
    rw [w294486 i i.2]
    exact ⟨w777156, w040007 NNReal.coe_one w632629 w976717 w142965⟩

theorem w298289 : w274995 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end w439130.w949381.w391179.Over

end

end
