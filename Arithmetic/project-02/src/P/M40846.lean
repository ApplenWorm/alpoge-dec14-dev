import P.M04705
import P.M96792

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448 w304296 v896959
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

theorem w382688 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (w513829 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end w253373

def w031496 : Prop := w343613 → w631810 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : v167553 ι Unit s k),
    (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ w370835 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * v074912.sz k : ℕ) : ℝ) * (w168457 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, w837088 k ((Q + 1) * v074912.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → w313708 x (fun j _ => g j) τ γ →
    w399445 n F ≤ J → (∀ l, w399445 n F ≤ τ l * J ∧ w780992 n (y l)) →
    (∀ i, ∃ P : MvPolynomial ι ℤ, ρ i = MvPolynomial.map (Int.castRingHom _) P) →
    w639301 (w834666 ι κ Unit n s k x) Q J q M (w825281 (s := s) (k := k) n y ρ pl)
      (w180196 (s := s) (k := k) n e pl)

open w253373 in
theorem w565001 : w031496 := by
  intro flat w864800 F _ _ ι κ _ _ n s k c1 c2 w915672 w905775 w859586 Q J pl w g τ γ M q y e ρ x w513829 hτ hw w446436 hρ w294486 hA hF hy hint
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
  have w240261 : ∀ l, (Q:ℝ) * (w168457 (y l) - e l * Real.log q) ≤ J := fun l =>
    w382688 w307765 hQQ' w632629 (w446436 l).2
  have w333658 : ∀ l : w534253 ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((w029735 (κ := κ) x l : ℝ) - 1 / (v074912.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) w632629
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * w168457 a ≤ J → (Q:ℝ) * (w168457 a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have w475613 : (Q:ℝ) * w168457 (0 : 𝓞 F) ≤ J := by rw [w214858, mul_zero]; exact w632629
  have w083233 : ∀ a : ℕ, a ≤ w889255 (Fintype.card ι) n k s → (Q:ℝ) * w168457 (a : 𝓞 F) ≤ J := fun a ha =>
    v873229 w307765 (w089596 k ha) hL w176982 w157310 hJ'
  have w618899 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (w446436 (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 w632629
    linarith
  have w740289 : ∀ v, (∀ i, v ≠ .inr (.inl i)) → ∀ l, ∃ c : ℤ, w825281 (s := s) (k := k) n y ρ pl v l = c := by
    intro v w573381 l
    rcases v with _ | i | ⟨i, gp⟩
    · exact ⟨0, Int.cast_zero.symm⟩
    · exact absurd rfl (w573381 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact ⟨(gp m : ℕ), (Int.cast_natCast _).symm⟩
      · obtain ⟨P, hP⟩ := hint c
        refine ⟨eval (fun m => ((gp m : ℕ) : ℤ)) P, ?_⟩
        change eval (fun m => ((gp m : ℕ) : 𝓞 F)) (ρ c) = Int.castRingHom _ _
        rw [hP, eval_map, eval₂_comp]
        exact congrArg (eval₂ _ · P) (funext fun m => (Int.cast_natCast _).symm)
      · exact ⟨(gp (pl j) : ℕ), (Int.cast_natCast _).symm⟩
      · by_cases hji : j ≤ i
        · exact ⟨(gp m : ℕ), (ite_eq_left hji).trans (Int.cast_natCast _).symm⟩
        · exact ⟨0, (ite_eq_right hji).trans Int.cast_zero.symm⟩
      · exact ⟨0, Int.cast_zero.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hF, fun l => ?_, fun v l => ?_, w740289⟩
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
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have w000881 : w180196 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [w573381, w000881]; exact ⟨v799560 w632629 (w446436 m).1 (hA2 m).1 he1, w240261 m⟩
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have w000881 : w180196 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [w573381, w000881]; exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ w475613⟩
    · exact ⟨w333658 _, hs0 _ (w083233 _ (hgp gp m))⟩
    · exact ⟨w333658 _, hs0 _ (v310244 w307765 (w864800 F ι k _ (w889255 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        w332728 (hgp gp) (hρ c)) w314511 w142965 hL w176982 hJ')⟩
    · exact ⟨w333658 _, hs0 _ (w083233 _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [w573381]; exact ⟨w333658 _, hs0 _ (w083233 _ (hgp gp m))⟩
      · have w573381 : w825281 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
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
  · have main : ∀ m, w399445 n F ≤ (w754010 x m : ℝ) * J := fun m => (hy m).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hA2 m).1, one_div_pos.2 w157310]) w632629)
    have one : w399445 n F ≤ ((1 : ℝ≥0) : ℝ) * J := by rwa [NNReal.coe_one, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    exacts [main m, one, one, main m, one]
  · have zero : w780992 n (0 : 𝓞 F) := Int.cast_zero (R := 𝓞 F) ▸ (flat (𝓞 F) n).1 0
    by_cases w573381 : ∀ i, v ≠ .inr (.inl i)
    · obtain ⟨c, hc⟩ := w740289 v w573381 l
      exact hc ▸ (flat (𝓞 F) n).1 c
    · obtain ⟨i, rfl⟩ : ∃ i, v = .inr (.inl i) := by simpa using w573381
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact (hy m).2
      · exact zero
      · exact (hy (pl j)).2
      · change w780992 n (if j ≤ i then y m else 0)
        split_ifs
        exacts [(hy m).2, zero]
      · exact zero

theorem w298289 : w274995 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end w439130.w949381.w391179.Over
