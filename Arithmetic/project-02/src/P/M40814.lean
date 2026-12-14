import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w213758 : w960445 := by
  intro cl w590779 co lo w072722 rc w293067 w785338 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have w107538 := fun i => (w293067 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have w168633 : ∀ j i, M.w393737 X n i (q j) ≤ 1 := fun j => (w522136 hM w590779 ht hg hn (hq j) 1).1 ((w927731 hon).1 j).le
  have w305471 : ∀ x ∈ D, ∀ h, (∀ i, M.w393737 X n i h ≤ 1) → (∀ y ∉ D, y.v494659 (-(n * X.K y)) h) → ∀ j,
      w623087 b.1 (v325187 X n (w481399 M x) x j (v056009 X n a h))
        (w366237 S n (w840902 M) (M.sp x) j (w713079 S n (w947302 M a) (M.w785338 X n h))) := fun x hx h w573381 hr j => by
    rw [← show M.w785338 X n (v056009 X n a h) = _ from funext fun i => (w107538 i h (w573381 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (w107538 _ h (w573381 _)).1 (fun y hy e => ?_) j
    have w492350 : y ∉ D := fun w492350 => hy (hI.marks.1 w492350 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.w768506 cl.w477299)).2.1 (hI.w045661.2 y w492350) h).2 n (hr y w492350)
  have w770535 := fun x hx j => w305471 x hx (q j) (w168633 j) fun y _ => by simpa using (w183966 cl).1 (hq j) y
  have tail := fun j i => w452376 hM (n := n) (i := i) D fun x hx => w452376 hM (Finset.range N) fun l _ =>
    w755185 hM (w770535 x hx j (w571971 l)) ((he x hx).2 l i)
  have m768693 : ∀ j j', ∃ l : L, w623087 b.1 (m j j') l := fun j j' => by
    refine ((w072722 L Ω F t ht hg X b S M hM).1 _).1 (((w927731 hon).2 (m j) j').trans ?_)
    rw [w522136 hM w590779 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (w926232 hM (w107538 i _ (w168633 j i)).1 (tail j i).1).1
  choose m' hm' using m768693
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (w766307 _ fun j _ => hm' j j).add (w766307 _ fun x hx => w766307 _ fun j _ =>
      (w305471 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).v121055
        (((w785338 L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (w793448 _)))
    have w713276 : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne w713276] using (w183966 cl).1 ((he x hx).1 j).1 y
  · have hd := w452376 hM (n := n) (i := i) Finset.univ fun l _ => w755185 hM (hm' j l) (w168633 l i)
    have := (w735435 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (w107538 i _ (w168633 j i)).2] at this
    simpa [Finset.sum_apply] using this

end w439130.w902588.v581810
