module

public import P.M81768
public import P.M67664
public import P.M73837
public import P.M59184
public import P.M68071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w834809

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560

variable (A : v746865) {w035071 w323562 w960810 w719322 w361617 w949565 w880310 w334581 : Type} [Fintype w035071] [Fintype w323562] [Fintype w960810] [Fintype w719322]

set_option maxHeartbeats 800000 in
theorem w121327 {r : w131897 → w035071} {B'' : w131897 → w323562} {X' : w131897 → w960810} {c : w131897 → w719322} {B' : w131897 → w361617}
    {X : w131897 → w949565} {V : w131897 → w880310} {W : w131897 → w334581}
    (hU : w369767 (fun o => (r o, B'' o, X' o, c o)))
    (w239123 : w704569 B' (v908891 r (v908891 B'' c))) (w294697 : w704569 (v908891 r (v908891 B'' c)) (v908891 B' c))
    (w901678 : Indep B' (v908891 X' c)) (w636690 : w704569 X (v908891 X' c)) (w072954 : w704569 V (v908891 B'' X'))
    (w292249 : Indep W c)
    {f x y z : A.M.F} (w029106 : f.v463997 = 0) (hx0 : x.v463997 = 0) (hy0 : y.v463997 = 0) (w333658 : z.v463997 = 0)
    (hff : v050344 W f) (hxf : v050344 V x) (hyf : v050344 X y) (hzf : v050344 X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (w069535 : H c ≤ T) (w054564 : H B' ≤ T)
    (h1 : dist (f ⊞₂ w851296 A.tow058570 B') (y ⊞₂ w851296 A.tow058570 B') ≤ ε)
    (h2 : dist (f ⊞₂ w851296 A.tow058570 r) (x ⊞₂ w851296 A.tow058570 r) ≤ ε)
    (h3 : w530770 x (w851296 A.tow058570 B'') ≤ o)
    (hC : dist (x ⊞₂ w851296 A.tow058570 B'') (z ⊞₂ w851296 A.tow058570 B'') ≤ δ)
    (w800715 : -ℓ ≤ w530770 f (w851296 A.tow058570 (v908891 B'' c))) :
    dist (y ⊞₂ w851296 A.tow058570 c) (z ⊞₂ w851296 A.tow058570 c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (v908891 r (v908891 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (v908891 B'' c))) + 2 * ℓ) := by
  classical
  let eA : w035071 × w323562 × w960810 × w719322 ≃ w719322 × ((w323562 × w960810) × w035071) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : w035071 × w323562 × w960810 × w719322 ≃ ((w323562 × w960810) × w719322) × w035071 :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w164545 : w035071 × w323562 × w960810 × w719322 ≃ (w323562 × w960810) × (w035071 × w719322) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w121947 : w035071 × w323562 × w960810 × w719322 ≃ w323562 × ((w035071 × w960810) × w719322) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w767853 : w369767 (v908891 c (v908891 (v908891 B'' X') r)) := w523873 hU eA
  have w109544 : w369767 (v908891 (v908891 (v908891 B'' X') c) r) := w523873 hU eB
  have w899486 : w369767 (v908891 (v908891 B'' X') (v908891 r c)) := w523873 hU w164545
  have w953646 : w369767 (v908891 B'' (v908891 (v908891 r X') c)) := w523873 hU w121947
  have w585370 : Indep c (v908891 (v908891 B'' X') r) := (w250976.1 w767853).2.2
  have w932084 : Indep (v908891 (v908891 B'' X') c) r := (w250976.1 w109544).2.2
  have w176746 : Indep (v908891 B'' X') (v908891 r c) := (w250976.1 w899486).2.2
  have w710860 : Indep B'' (v908891 (v908891 r X') c) := (w250976.1 w953646).2.2
  have w457865 : w704569 (v908891 B'' c) (v908891 (v908891 B'' X') c) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have w774279 : Indep r (v908891 B'' c) := w932084.symm.mono (w656511 _) w457865
  have w662666 : Indep c (v908891 B'' X') := w585370.mono (w656511 _) (w918754 _ _)
  have w291834 : Indep B'' c := w710860.mono (w656511 _) (w240671 _ _)
  have w786191 : w704569 (v908891 r c) (v908891 (v908891 r X') c) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have w046733 : Indep B'' (v908891 r c) := w710860.mono (w656511 _) w786191
  have w247500 : Indep (v908891 X' c) B' := w901678.symm
  have w202744 : Indep B' c := w901678.mono (w656511 _) (w240671 _ _)
  have w164871 : Indep r c := w774279.mono (w656511 _) (w240671 _ _)
  have hLr : Loc r := w932084.2.1
  have hLc : Loc c := w585370.1
  have w928614 : Loc B'' := w710860.1
  have w769837 : Loc B' := w901678.1
  have w547095 : Loc (v908891 X' c) := w901678.2.1
  have w761073 : Loc (v908891 (v908891 B'' X') c) := w932084.1
  have w489792 : Loc (v908891 B'' X') := w176746.1
  have w868148 : Loc (v908891 r c) := w176746.2.1
  have w804603 : Loc (v908891 B'' c) := v724198.w863886 w928614 hLc Prod.mk
  have w068228 : Loc (v908891 r (v908891 B'' c)) := v724198.w863886 hLr w804603 Prod.mk
  have w653950 : w521195 (w851296 A.tow058570 r) := w386961 hLr
  have w467463 : w521195 (w851296 A.tow058570 c) := w386961 hLc
  have w781277 : w521195 (w851296 A.tow058570 B'') := w386961 w928614
  have w362151 : w521195 (w851296 A.tow058570 B') := w386961 w769837
  have w043592 : w521195 (w851296 A.tow058570 (v908891 B'' c)) := w386961 w804603
  have w498638 : w521195 (w851296 A.tow058570 (v908891 r c)) := w386961 w868148
  have w277930 : v050344 r (w851296 A.tow058570 r) := w866599 hLr
  have w645206 : v050344 c (w851296 A.tow058570 c) := w866599 hLc
  have w577721 : v050344 B' (w851296 A.tow058570 B') := w866599 w769837
  have w413455 : v050344 (v908891 r c) (w851296 A.tow058570 (v908891 r c)) := w866599 w868148
  have w680167 : v050344 (v908891 X' c) (w851296 A.tow058570 c) := w645206.mono (w240671 _ _)
  have w548373 : v050344 (v908891 B'' X') (w851296 A.tow058570 B'') := (w866599 w928614).mono (w918754 _ _)
  have w374124 : v050344 (v908891 (v908891 B'' X') c) (w851296 A.tow058570 (v908891 B'' c)) := (w866599 w804603).mono w457865
  have w821579 : w704569 V (v908891 (v908891 B'' X') c) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h; exact w072954 ω ω' (by simp only [v908891, Prod.mk.injEq]; exact h.1)
  have w559953 : v050344 (v908891 (v908891 B'' X') c) x := hxf.mono w821579
  have w038108 : v050344 (v908891 B'' X') x := hxf.mono w072954
  have w098093 : v050344 (v908891 B'' X') z := hzf.mono (w240671 _ _)
  have w038806 : v050344 (v908891 X' c) y := hyf.mono w636690
  have w857337 : v050344 (v908891 X' c) z := hzf.mono (w918754 _ _)
  have w086941 : w521195 f := w518011 w029106
  have w733626 : w521195 x := w518011 hx0
  have ny : w521195 y := w518011 hy0
  have nz : w521195 z := w518011 w333658
  have w988056 : w521195 (x ⊞₂ w851296 A.tow058570 (v908891 B'' c)) :=
    w518011 (by rw [w560912.w115079, hx0, w043592.v463997, add_zero])
  have w404231 : w521195 (x ⊞₂ w851296 A.tow058570 B'') := w518011 (by rw [w560912.w115079, hx0, w781277.v463997, add_zero])
  have w564780 : w521195 (z ⊞₂ w851296 A.tow058570 B'') := w518011 (by rw [w560912.w115079, w333658, w781277.v463997, add_zero])
  have w929684 : w521195 (y ⊞₂ w851296 A.tow058570 c) := w518011 (by rw [w560912.w115079, hy0, w467463.v463997, add_zero])
  have w703791 : w521195 (z ⊞₂ w851296 A.tow058570 c) := w518011 (by rw [w560912.w115079, w333658, w467463.v463997, add_zero])
  have hG := w878789 (W := A.tow058570) w291834
  have hFs := w878789 (W := A.tow058570) w774279
  have w443744 := w878789 (W := A.tow058570) w202744
  have w345919 := w878789 (W := A.tow058570) w164871
  have h1s : w704569 (v908891 B' c) (v908891 r (v908891 B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [v908891, Prod.mk.injEq] at h; exact h.2.2
    simp only [v908891, Prod.mk.injEq]; exact ⟨w239123 ω ω' h, hc⟩
  have hbc : w851296 A.tow058570 (v908891 B' c) = w851296 A.tow058570 (v908891 r (v908891 B'' c)) := w715882 h1s w294697
  have w946528 : w704569 (v908891 c B') (v908891 B' c) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have w748344 : w704569 (v908891 B' c) (v908891 c B') := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have w536415 : w851296 A.tow058570 (v908891 c B') = w851296 A.tow058570 (v908891 B' c) := w715882 w946528 w748344
  have hs1 : w704569 (v908891 r (v908891 B'' c)) (v908891 B'' (v908891 r c)) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have w344415 : w704569 (v908891 B'' (v908891 r c)) (v908891 r (v908891 B'' c)) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have w122422 : w851296 A.tow058570 (v908891 r (v908891 B'' c)) =
      w851296 A.tow058570 B'' ⊞₂ w851296 A.tow058570 (v908891 r c) := by
    rw [w715882 hs1 w344415]; exact (w878789 (W := A.tow058570) w046733).1
  have w254702 : ∀ {Γ : Type} {Z : w131897 → Γ}, Loc Z → w225675 (w851296 A.tow058570 Z) = √(H Z) := by
    intro Γ Z w512847
    rw [← w761826 (W := A.tow058570) w512847, Real.sqrt_sq (w603083 _)]
  have w664309 : w530770 (w851296 A.tow058570 (v908891 r (v908891 B'' c))) (w851296 A.tow058570 r) = H r :=
    w040912 w068228 (w918754 _ _)
  have w065673 := w828581 (w851296 A.tow058570 (v908891 r (v908891 B'' c))) f (w851296 A.tow058570 r)
  have w510108 := (abs_le.1 (w366186 (w851296 A.tow058570 (v908891 r (v908891 B'' c)))
    (f ⊞₂ w851296 A.tow058570 r) (x ⊞₂ w851296 A.tow058570 r))).2
  have w479221 := (w986775 (W := A.tow058570) w932084 w733626 w043592 w988056 w559953 w374124 w277930 w277930).2.1
  have w559677 : w530770 (w851296 A.tow058570 r) (w851296 A.tow058570 r) = H r := w040912 hLr (w656511 _)
  have w626856 : w530770 x (w851296 A.tow058570 (v908891 B'' c)) = w530770 x (w851296 A.tow058570 B'') := by
    rw [hG.1, w044525, w661912, w368836.w627729 w662666 w467463 w645206 w548373 w038108, w044525]
  have w150346 : w530770 (w851296 A.tow058570 (v908891 r (v908891 B'' c))) (x ⊞₂ w851296 A.tow058570 r) =
      w530770 x (w851296 A.tow058570 B'') + H r := by
    rw [hFs.1, w661912, w044525, w479221, w559677, w626856]
  have w665954 : w225675 (w851296 A.tow058570 (v908891 r (v908891 B'' c))) * dist (f ⊞₂ w851296 A.tow058570 r)
      (x ⊞₂ w851296 A.tow058570 r) ≤ √(H (v908891 r (v908891 B'' c))) * ε := by
    rw [w254702 w068228]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have w886459 : w530770 f (w851296 A.tow058570 (v908891 r (v908891 B'' c))) ≤ o + ε * √(H (v908891 r (v908891 B'' c))) := by
    have c1 := w044525 f (w851296 A.tow058570 (v908891 r (v908891 B'' c)))
    have c2 := w044525 (w851296 A.tow058570 (v908891 r (v908891 B'' c))) (w851296 A.tow058570 r)
    linarith
  have w370639 : w530770 f (w851296 A.tow058570 c) = 0 := by
    have := w368836.w627729 w292249.symm w467463 w645206 (w080701.v887503.w918122 W) hff
    rw [w360789, w468558] at this
    rw [w044525]; exact this
  have w681963 : 0 ≤ o + ε * √(H (v908891 r (v908891 B'' c))) := by positivity
  have w286148 : w530770 f (w851296 A.tow058570 (v908891 c B')) ≤ o + ε * √(H (v908891 r (v908891 B'' c))) := by
    rw [w536415, hbc]; exact w886459
  have w684279 : w704569 (v908891 (v908891 X' c) c) (v908891 X' c) := by
    intro ω ω' h; simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have w407511 := v542217.w775251 A (U := c) (V := B') (Z := v908891 X' c) hLc w769837 w547095
    (w202744.symm) (w247500.mono w684279 (w656511 _)) w029106 hy0 w038806 hΛ w681963 w069535 w054564 h1 w286148
    (by rw [w370639]; linarith)
  have w884570 := w076614 A w202744 f
  have w902982 : w530770 (y ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 c) = w530770 y (w851296 A.tow058570 c) := by
    rw [w661912]; exact w368836.w627729 w901678 w362151 w577721 w038806 w680167
  have w079369 := (abs_le.1 (w366186 (w851296 A.tow058570 c)
    (f ⊞₂ w851296 A.tow058570 B') (y ⊞₂ w851296 A.tow058570 B'))).2
  have w361123 : w225675 (w851296 A.tow058570 c) * dist (f ⊞₂ w851296 A.tow058570 B') (y ⊞₂ w851296 A.tow058570 B') ≤
      √(H c) * ε := by
    rw [w254702 hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have w115621 : dist ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c) (f ⊞₂ w851296 A.tow058570 (v908891 B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (v908891 r (v908891 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := w044525 (w851296 A.tow058570 c) (f ⊞₂ w851296 A.tow058570 B')
    have c2 := w044525 (w851296 A.tow058570 c) (y ⊞₂ w851296 A.tow058570 B')
    rw [w370639] at w884570
    linarith
  have w644158 := le_trans (le_abs_self _) (Real.abs_le_sqrt w115621)
  have w887049 := (w986775 (W := A.tow058570) w247500 ny w467463 w929684 w038806 w680167 w577721 (w080701.v887503.w918122 B')).2.2
  simp only [w360789] at w887049
  have w727708 : dist ((y ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c)
      ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c) ≤ ε := by
    have := w933315 (y ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 c) (f ⊞₂ w851296 A.tow058570 B')
      (w851296 A.tow058570 c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have w597132 := w076614 A w774279 f
  have w549859 : w530770 (x ⊞₂ w851296 A.tow058570 r) (w851296 A.tow058570 (v908891 B'' c)) =
      w530770 x (w851296 A.tow058570 (v908891 B'' c)) := by
    rw [w661912]; exact w368836.w627729 w932084.symm w653950 w277930 w559953 w374124
  have w292938 := (abs_le.1 (w366186 (w851296 A.tow058570 (v908891 B'' c))
    (f ⊞₂ w851296 A.tow058570 r) (x ⊞₂ w851296 A.tow058570 r))).2
  have w082364 : w225675 (w851296 A.tow058570 (v908891 B'' c)) * dist (f ⊞₂ w851296 A.tow058570 r) (x ⊞₂ w851296 A.tow058570 r) ≤
      √(H (v908891 B'' c)) * ε := by
    rw [w254702 w804603]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have w371067 : dist ((f ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
      (f ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (v908891 B'' c))) + 2 * ℓ := by
    have c1 := w044525 (w851296 A.tow058570 (v908891 B'' c)) (f ⊞₂ w851296 A.tow058570 r)
    have c2 := w044525 (w851296 A.tow058570 (v908891 B'' c)) (x ⊞₂ w851296 A.tow058570 r)
    linarith
  have w933416 := le_trans (le_abs_self _) (Real.abs_le_sqrt w371067)
  have w586233 : dist ((f ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
      ((x ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c)) ≤ ε := by
    have := w933315 (f ⊞₂ w851296 A.tow058570 r) (w851296 A.tow058570 (v908891 B'' c)) (x ⊞₂ w851296 A.tow058570 r)
      (w851296 A.tow058570 (v908891 B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have w831942 := w076614 A w774279 x
  rw [w549859, sub_self] at w831942
  have w763863 : dist ((x ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
      (x ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm w831942 (sq_nonneg _))
  have w081867 := (w986775 (W := A.tow058570) w176746 w733626 w781277 w404231 w038108 w548373 (w080701.v887503.w918122 _) w413455).2.2
  have w789215 := (w986775 (W := A.tow058570) w176746 nz w781277 w564780 w098093 w548373 (w080701.v887503.w918122 _) w413455).2.2
  simp only [w360789, w305512] at w081867 w789215
  have w009132 : dist (x ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c))) (z ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c))) ≤ δ := by
    rw [w122422, w081867, w789215]
    have := w933315 (x ⊞₂ w851296 A.tow058570 B'') (w851296 A.tow058570 (v908891 r c)) (z ⊞₂ w851296 A.tow058570 B'')
      (w851296 A.tow058570 (v908891 r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have w561016 := (w986775 (W := A.tow058570) w247500 nz w467463 w703791 w857337 w680167 (w080701.v887503.w918122 B') w577721).2.2
  simp only [w360789, w305512] at w561016
  have w714430 : z ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c)) = (z ⊞₂ w851296 A.tow058570 c) ⊞₂ w851296 A.tow058570 B' := by
    rw [← hbc, w443744.1, w661912 (w851296 A.tow058570 B'), w561016]
  have w139572 := v542217.w447736 A (X := v908891 X' c) (c := B') w547095 w769837 w247500
    (by rw [w560912.w115079, hy0, w467463.v463997, add_zero]) (by rw [w560912.w115079, w333658, w467463.v463997, add_zero])
    (w181844.w005887 w038806 w680167) (w181844.w005887 w857337 w680167) 1
  simp only [one_smul] at w139572
  rw [← w139572, ← w887049, ← w714430]
  rw [hbc] at w644158
  have t1 := dist_triangle ((y ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c)
    ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c) (f ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c)))
  have t2 := dist_triangle (f ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c)))
    ((f ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
    ((x ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
  have w823203 := dist_triangle ((x ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
    (x ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c))) (z ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c)))
  have w748634 := dist_triangle ((y ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c)
    (f ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c))) ((x ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c))
  have w874698 := dist_triangle ((y ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 c)
    ((x ⊞₂ w851296 A.tow058570 r) ⊞₂ w851296 A.tow058570 (v908891 B'' c)) (z ⊞₂ w851296 A.tow058570 (v908891 r (v908891 B'' c)))
  rw [dist_comm] at w933416
  linarith

end w920300.v476208.w834809
