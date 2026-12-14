module
public import P.M52367
public import P.M14197

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.w801807
open w883580.w579144

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem w525904 (H : w579144.v724991 e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.w917391
  have h2 : 0 < 1 / (2 * e) := by have := H.w126749; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem v105993 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.T e x y w i = 0 :=
  (w579144.w636524 H).2 i (by omega)

theorem w051624 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.w927159 e x y w i = 0 := by
  unfold w579144.w927159
  rw [v105993 H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.w851020.le

theorem w562895 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.q e x y w n i = 0 := by
  unfold w579144.q
  rw [w051624 H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem w079760 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.p e x y w n i = 0 := by
  unfold w579144.p w579144.v918804
  rw [w562895 H hi, w051624 H hi, v105993 H hi]
  norm_num

theorem w065137 (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : w825613.w321511 γ e w i = 0 := by
  unfold w825613.w321511 w825613.w742702
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem w891830 (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : w825613.w136937 e w i = 0 := by
  unfold w825613.w136937
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem w546340 (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    w825613.w321511 γ e w (i + 1) ≤ w825613.w321511 γ e w i := by
  have h1 : w825613.w742702 γ w (i + 1) = w i := by
    unfold w825613.w742702
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ w825613.w742702 γ w i := by
    unfold w825613.w742702
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold w825613.w321511
  exact max_le_max (by linarith) le_rfl

theorem w254047 (hw : Antitone w) (i : ℕ) : w825613.w136937 e w (i + 1) ≤ w825613.w136937 e w i := by
  unfold w825613.w136937
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem w346709 (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    w825613.w321511 γ e w i ≤ S + 1 := by
  have h1 : w825613.w742702 γ w i ≤ S + 1 := by
    unfold w825613.w742702
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold w825613.w321511
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem w623146 (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    w825613.w136937 e w i ≤ S + 1 := by
  unfold w825613.w136937
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem w773439 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.w034423 e x y w i = 0 :=
  w065137 _ H.w126749 H.w052129 (w525904 H) hi

theorem w450656 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.w397505 e w i = 0 :=
  w891830 H.w126749 H.w052129 (w525904 H) hi

theorem w390335 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.w295574 e x y w n i = 0 := by
  unfold w579144.w295574
  rw [w079760 H hi, w773439 H hi, w051624 H hi]
  norm_num

theorem w146883 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : w579144.w848998 e x y w n i = 0 := by
  unfold w579144.w848998
  rw [w562895 H hi, w450656 H hi, w051624 H hi]
  norm_num

theorem w163414 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    w579144.p e x y w n (i + 1) ≤ w579144.p e x y w n i :=
  (w579144.w371635 H i).2.2.2.trans (w579144.w371635 H i).2.1

theorem w702459 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    w579144.q e x y w n (i + 1) ≤ w579144.q e x y w n i :=
  (w579144.w371635 H (i + 1)).2.1.trans (w579144.w371635 H i).2.2.2

theorem w869355 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    w579144.w436240 e x y w n (i + 1) ≤ w579144.w436240 e x y w n i :=
  (w579144.w711526 H i (by omega)).2.2.2.trans (w579144.w711526 H i (by omega)).2.2.1

theorem w158874 (H : w579144.v724991 e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    w579144.w467756 e x y w n (i + 1) ≤ w579144.w467756 e x y w n i :=
  (w579144.w711526 H (i + 1) hi).2.2.1.trans (w579144.w711526 H i (by omega)).2.2.2

theorem w392404 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    w579144.a' e x y w n i ≤ S + 1 + n := by
  have h := w579144.w371635 H i
  unfold w579144.a'
  linarith [hS i]

theorem w103666 (i : ℕ) : w579144.w436240 e x y w n i ≤ w579144.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem w615642 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.w882158 0, hS 0]

theorem w713449 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.w882158 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem w345605 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    w579144.w436240 e x y w n i ≤ S + 1 + n :=
  (w103666 i).trans (w392404 H hS i)

theorem w767163 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    w579144.w295574 e x y w n (i + 1) ≤ max (w579144.w295574 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (w579144.w621444 H (i + 1) hi).1, ← (w579144.w621444 H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (w869355 H hi) _) le_rfl)
  · rw [w390335 H hi]
    exact le_max_right _ _

theorem w587539 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    w579144.w848998 e x y w n (i + 1) ≤ max (w579144.w848998 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (w579144.w621444 H (i + 1) hi).2, ← (w579144.w621444 H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (w158874 H hi) _) le_rfl)
  · rw [w146883 H hi]
    exact le_max_right _ _

theorem w421974 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    w579144.w295574 e x y w n i ≤ S + 1 + n := by
  have h0 := w615642 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (w579144.w621444 H i hi).1]
    have h1 := w345605 H hS i
    unfold w579144.w456816
    exact max_le (by linarith [H.w126749]) (w713449 H hS)
  · rw [w390335 H hi]
    exact w713449 H hS

theorem w725792 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    w579144.w848998 e x y w n i ≤ S + 1 + n := by
  have h0 := w615642 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (w579144.w621444 H i hi).2]
    have h1 := w345605 H hS i
    have h2 := (w579144.w711526 H i hi).2.2.1
    unfold w579144.w456816
    exact max_le (by linarith [H.w126749]) (w713449 H hS)
  · rw [w146883 H hi]
    exact w713449 H hS

theorem w481597 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then w579144.w436240 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then w579144.w436240 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [w869355 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem w441100 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then w579144.w467756 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then w579144.w467756 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [w158874 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem w735934 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then w579144.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then w579144.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold w579144.c'
    exact le_max_of_le_left (by linarith [w163414 H i, H.w010805 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem w547347 (H : w579144.v724991 e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then w579144.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then w579144.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold w579144.a'
    exact le_max_of_le_left (by linarith [w702459 H i, H.w010805 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem w907678 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then w579144.w436240 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := w615642 H hS
  split_ifs with hi
  · linarith [w345605 H hS i]
  · exact w713449 H hS

theorem w387644 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then w579144.w467756 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := w615642 H hS
  split_ifs with hi
  · linarith [w345605 H hS i, (w579144.w711526 H i hi).2.2.1]
  · exact w713449 H hS

theorem w133489 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then w579144.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := w615642 H hS
  split_ifs with hi
  · unfold w579144.c'
    linarith [hS i, (w579144.w371635 H i).2.2.1]
  · exact w713449 H hS

theorem w256299 (H : w579144.v724991 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then w579144.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := w615642 H hS
  split_ifs with hi
  · exact w392404 H hS i
  · exact w713449 H hS

end Point

end w883580.w801807
