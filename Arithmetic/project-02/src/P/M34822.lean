import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w961446 : w611624 := by
  intro cl w222759 w590779 co w072722 L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.w104225.1 hx
  have w628036 : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [w289150.Over, op]
  obtain ⟨c1, c2, w915672, -⟩ := w222759.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, w617143⟩ := c1 x (M.w827493 x)
  change x.v121985 (w481399 M x) = 1 at w617143
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have w569478 : M.v (M.sp x).1 (w481399 M x) = 1 := by rw [w481399, Valuation.map_sub_eq_of_lt_left _ (w915672 ▸ small), w915672]
  have w744206 : M.red (M.sp x).1 (w481399 M x) = w840902 M (M.sp x) := by
    rw [w481399, hM.tow398337.w286203 w915672.le small.le, (hM.w156057 _ _ small.le).2 small, sub_zero, w840902]
  have w094225 : X.D (w481399 M x) = X.D (M.par (M.sp x)) := by simp [w481399]
  have z0 : w481399 M x ≠ 0 := fun h => by simp [h] at w569478
  have w438876 : ∀ y ≠ x, M.sp y = M.sp x → y.v121985 (w481399 M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((w628036 y).2 e)
    have rc := y.w133803 cl.w041664 (x.val (M.par (M.sp x)))
    refine (y.v385516 cl z0 (y.w305260 cl.w633397 cl.w252861 r rc)).1 ?_
    rw [w481399, y.v701206 cl r rc, y.w154774 cl.w633397 cl.w252861 cl.w041664 cl.w701526, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(w628036 y).2 e, h⟩ ⟨M.w827493 x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.v494659 (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.v494659 0 h) →
      w481399 M x ^ j * h ∈ M.v129527 (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (w481399 M x ^ j * h) ≤ 1 := by simpa [w569478] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.w058150 cl.w633397 (n := j) (Or.inr (by rw [y.w674486 cl.w633397 z0, w617143, mul_one])) h2
    · simpa using y.w058150 cl.w633397 (n := 0) (a := w481399 M x ^ j)
        (Or.inr (by rw [y.w674486 cl.w633397 z0, w438876 y e ((w628036 y).1 hy), mul_zero])) (h3 y e ((w628036 y).1 hy))
  have w517237 : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (w481399 M x ^ j * h) = w840902 M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.w574632 _ _ _ (by simp [w569478]) h1, hM.tow398337.w096968 w569478, w744206]
  obtain ⟨a1, -, a3, w560602, w531508, -, a7, -⟩ := co Ω F X x _ w617143
  obtain ⟨w747348, -, w462446, w810668, w623347, -, w331617, -⟩ := co L _ (S.X _) (M.sp x).2 (w840902 M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.v129527 (M.sp x),
      w623087 b.1 (x.v010477 (w481399 M x) m h) ((M.sp x).2.v010477 (w840902 M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.w827493 x)), ← w331617 _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.w827493 x)
    | succ m ih =>
      intro h hh
      have w733006 : w623087 b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (w793448 0).v121055 ((hM.value _ h hh).2 x (M.w827493 x))
      have w427383 : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact w733006.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 w427383
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.w424189 cl (hh.1 x (M.w827493 x)))
        fun y _ e => cl.w252861 Ω F y _ _ _ (hh.1 y ((w628036 y).2 e)) (y.w133803 cl.w041664 _))
      rw [w517237 _ _ v1, hM.w315292 _ _ _ hh.2.1 w427383, hM.tow398337.w692426 (b.v179990 _) w733006, a3, w462446, a1, w747348,
        w560602, w810668, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.v494659 0 h) → ∀ i,
      w623087 b.1 (x.v010477 (w481399 M x) i h) ((M.sp x).2.v010477 (w840902 M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.v121985 h).natAbs) _ (mem (i.natAbs + (x.v121985 h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [w517237 _ _ h1, a3, w462446] at this
    simpa using this
  refine ⟨w617143, w094225, w569478, w744206, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (w072722 L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [w366237, v325187, v325187, w094225, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((w628036 y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end w439130.w902588.v581810
