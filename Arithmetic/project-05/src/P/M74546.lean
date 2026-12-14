import P.M95081

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.v686540
open w357961 MvPolynomial w304296
open w439130.E w439130.E.w735106

variable [v074912]

theorem w382688 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (w513829 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem w883166 : w593562 := by
  intro w864800 ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w859586 Q J pl w g τ γ M q y e ρ x w513829 hτ hw w780477 w446436 hρ w294486 hA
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
  have w314511 : ((Q:ℝ) + 1) * (v074912.sz k : ℝ) ≤ (((Q + 1) * v074912.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * v074912.sz k : ℕ) : ℝ) := by nlinarith
  have w332728 : 0 < (Q + 1) * v074912.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := v074912.w641148 k; omega)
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
  have w240261 : ∀ l, (Q:ℝ) * (v023688 (y l) - e l * Real.log q) ≤ J := fun l =>
    w382688 w307765 hQQ' w632629 (w446436 l).2
  have w333658 : ∀ l : w534253 ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((w029735 (κ := κ) x l : ℝ) - 1 / (v074912.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) w632629
  have hs0 : ∀ a : ℤ, (Q:ℝ) * v023688 a ≤ J → (Q:ℝ) * (v023688 a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have w618899 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (w446436 (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 w632629
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((w339329 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((w029735 (κ := κ) x l : ℝ) - 1 / (v074912.sz k : ℝ)) * J ∧
      (Q : ℝ) * (v023688 (w565859 (s := s) (k := k) n y w ρ pl v l) -
        ((w339329 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨v799560 w632629 (w446436 m).1 (hA2 m).1 he1, w240261 m⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · refine ⟨v150566 NNReal.coe_one w632629 (w618899 j f) w142965, ?_⟩
      have h := w240261 (pl j f)
      rw [w294486 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have w573381 : w565859 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          if_pos hji
        have w000881 : w339329 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := if_pos hji
        rw [w573381, w000881]; exact ⟨v799560 w632629 (w446436 m).1 (hA2 m).1 he1, w240261 m⟩
      · have w573381 : w565859 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        have w000881 : w339329 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [w573381, w000881]; exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v873229 w307765 (w536627 k (hgp gp m)) hL w176982 w157310 hJ')⟩
    · exact ⟨w333658 _, hs0 _ (v310244 w307765 (w864800 ι k _ (w889255 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        w332728 (hgp gp) (hρ c)) w314511 w142965 hL w176982 hJ')⟩
    · have w573381 : w565859 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [w573381]
      exact ⟨w333658 _, hs0 _ (v873229 w307765 (w536627 k (hgp gp _)) hL w176982 w157310 hJ')⟩
    · by_cases hji : j ≤ i
      · have w573381 : w565859 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [w573381]; exact ⟨w333658 _, hs0 _ (v873229 w307765 (w536627 k (hgp gp m)) hL w176982 w157310 hJ')⟩
      · have w573381 : w565859 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [w573381]; exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
    · exact ⟨w333658 _, hs0 _ (v356608 w632629)⟩
  · intro v w573381
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (w573381 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change w980071 κ x i l = w029735 (κ := κ) x l ∨
      (w980071 κ x i l = 0 ∧ w565859 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold w980071
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [w591434]) hl
      · exact absurd (by simp [w591434]) hl
      · exact absurd (by simp [w591434]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [w591434, h])
        exact if_neg hji
      · exact absurd (by simp [w591434]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, w777156, w976717⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * v023688 (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (v074912.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => w780477 (hq.trans w777156), w040007 NNReal.coe_one w632629 w976717 w142965⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end w439130.w949381.v686540
