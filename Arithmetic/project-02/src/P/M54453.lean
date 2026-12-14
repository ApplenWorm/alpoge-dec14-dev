import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w808815 : w789479 := by
  intro cl w222759 w590779 la w072722 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.w107538 i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.w429765 i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.tow398337.w511416 ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.tow398337.w511416 (s1 _) hh).1 (s2 _))
  have w624511 := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.tow398337.w585049 (s1 y) (s1 y'))
    rwa [hM.w574632 i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.w315292 i _ _
      (hM.tow398337.w585049 (s1 y) (w624511 y')) (hM.tow398337.w585049 (s1 y') (w624511 y)), hM.w574632 i _ _ (s1 y) (w624511 y'),
      hM.w574632 i _ _ (s1 y') (w624511 y), s2, s2] at this
  have w220534 : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.w369072, key _ (by rw [hM.ext]; exact b.v179990 l), (hM.w156057 i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.w315292 i _ _ (s1 y) (s1 y'), map_add, hM.w315292 i _ _ (w624511 y) (w624511 y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, w220534] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = w947302 M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.w302471 L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, w947302, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (w222759.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.w107538 i (v048733 X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (w590779 L Ω F t ht hg X b S M hM).1 i _ hz
  rw [w289150.w785338, zpow_one] at h2
  obtain ⟨h3, h4⟩ := w048352 hM (w793448 n) (hM.tow398337.w585049 h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [w289150.w393737, w289150.w785338, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.w315292 i _ _ ((le _).trans hq) h3, h4, hM.w574632 i _ _ h1 hq, h2, one _ hq]
  simp [w713079, v056009, (S.X i).hD, w289150.w785338, w947302, Algebra.smul_def, mul_assoc]

end w439130.w902588.v581810
