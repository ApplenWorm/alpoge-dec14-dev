import P.M54950
import P.M71891

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w357961.w080701.v645675 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

private theorem w727832 {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ w349483 t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [w349483, pow_succ, div_eq_mul_inv]
  gcongr

private theorem w750115 {t : ℝ} (ht : 1 ≤ t) : w349483 t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem w025518 : w246042 := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide w204204 hj hz hzJ hε₁ hε₂ w731726 w027689 h₁ h₂
  have ok := wide.ok
  have w789970 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, w035530⟩ := w439130.w181769.w949448 (n := n) hA h₀ 4 (w439130.w181769.v836415 (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in w439130.w181769.v620471, P s) → P s := fun h => w439130.w181769.w412563.1 h s ok
  have w035530 := ev w035530
  have w211270 := ev (w439130.w181769.w272938 n (C₀ := 10) (by omega))
  have hloc := ev (w439130.w181769.w426592 n h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)))
  have w104601 := ev (w439130.w181769.w904956 n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (w439130.w181769.w537993 n (C₀ := 10) (by omega))
  obtain ⟨-, w784412⟩ := ev w439130.w181769.w607795
  have hti := ev (w439130.w181769.w639933 8 6 (w439130.w181769.w056155 (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev w439130.w181769.w705811
  have hκ := ev (w439130.w181769.w861565 2 7 (w439130.w181769.w056155 (by norm_num)) (by omega))
  have w055339 := ev (w439130.w181769.w687751 2 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)))
  obtain ⟨ht, w326185, w308795⟩ := ev w439130.w181769.w580555
  have w764235 := ev (w439130.w181769.w028810 16 (w439130.w181769.w056155 (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.w008682 (w439130.w181769.v836415 (by intro _ _; omega))
  have w513829 : 16 ≤ s.J := w764235.trans (w326185.trans w308795)
  obtain ⟨hQ, -, w463900⟩ := w401774 (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.w950745 j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => w917709 _ j
  have zero : ∀ p, (𝒮 p).T.w950745 j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [v298554.w950745, w213991]
  set k := w124642 (v594492 s) + 2 with hk
  have w686601 := w355114 (J := s.J) (z := z / 2 + s.w637976 n 10) (by linarith) (by linarith) 0
  have sY := w355114 (J := s.J) (z := z - Real.log (w288375 z)) (by linarith) (by linarith) 1
  obtain ⟨w041028, hg, w745764⟩ := w211270 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have w794563 : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ v594492 s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ v594492 s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, w124642, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (v272779 k v) (by
    simpa [v272779] using (Nat.cast_le.2 v.2.le).trans w794563)
  choose E' w745764 using w745764
  choose E₁ E₂ w405995 w305471 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.w950745 j 1) ((𝒮 p).T.G j) _ _
    (w288375 z) (E' p) (w678998 _ hj m₁) (zero p ▸ w678998 _ hj m₀) (w294548 _ hj m₁) (zero p ▸ w294548 _ hj m₀) w686601.v807956 sY.v807956
    (w104601 z _ (by linarith) w041028) (w745764 p).1 (w745764 p).2.1 (w745764 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ w686601
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : w439130.w181769.v232698 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, w686601.v807956, sY.v807956, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    w405995, fun p v => w389734 (by linarith) (w405995 p) (w305471 p) (hg v)⟩
  obtain ⟨w, w775088, w418967⟩ := fibre (Q := w288375 z) U hA wide w204204 hj hQ (by linarith) hε₁ hε₂ w731726 w027689
  have t1 : 1 ≤ v594492 s := by linarith
  have w287050 := w727832 t1
  have w801816 := w750115 t1
  have w574061 : (v594492 s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (v594492 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (v594492 s)⁻¹ ^ 5 ≤ (v594492 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have w829122 : 8 * s.w109547 1 ≤ w349483 (v594492 s) := hti.trans w287050
  have w721173 : v739766 s * Real.log (w288375 z) ≤ s.lam * s.J :=
    mul_le_mul w784412 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have w634972 := pos 1
  have hfin := w035530 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * w349483 (v594492 s)) _ _ w _ hj m₁ (by linarith) w041028 w775088 ?_ w418967 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine w439130.w181769.w603088 hfin le_rfl ?_
    have := v106699 (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using w055339
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : w485201 s 5 = (v594492 s)⁻¹ ^ 5 := rfl
    linarith

end w439130.E.w969710
