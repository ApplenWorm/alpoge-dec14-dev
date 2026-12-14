import P.M04669
import P.M08185
import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w830683 : w377969 := by
  intro cl w222759 w590779 co lo w554305 kl w072722 rc w293067 w785338 w281353 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := w072722 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := w281353 L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.w107538 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have w305471 : ∀ q ∈ X.R 2 0, w460837 X 2 b.1 q ≤ 1 → w623087 b.1 (w076561 X a₀ q) (∑ x ∈ D, (M.sp x).2.v010477
      (w840902 M (M.sp x)) (-1) (M.w785338 X 2 q _ / (S.X _).D (w840902 M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (w481399 M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, w554305 Ω F X d a D _ N hI.lift hI.w045661 q hq]
    refine w766307 _ fun x hx => ?_
    obtain ⟨-, c2, w915672, -, w383179, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have w573381 := (w522136 hM w590779 ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le w573381
    rw [← (par _ 2 q).2 w573381, ← hM.w574632 _ _ _ v1 ((le _ _).trans w915672.le), c2, ← zpow_ofNat]
    refine w383179 _ (hM.tow398337.w585049 v1 ((le _ _).trans w915672.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((w222759.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (w183966 cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.w768506 cl.w477299)).2.1
      (hI.w045661.2 y fun h => hy (hD.1 h hx e)) (w481399 M x)).1
      (y.w305260 cl.w633397 cl.w252861 ((hM.par _).1.1 y (Or.inl e)) (y.w133803 cl.w041664 _))
    simpa using y.w058150 cl.w633397 r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.w393737 X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : w460837 X 2 b.1 q = b.1 c := by rw [(w590779 L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (w222759.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show w076561 X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (w305471 _ (Submodule.smul_mem _ c⁻¹ hq) ((w522136 hM w590779 ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [w182671 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (w522136 hM w590779 ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (w785338 L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((w222759.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (w234658 M ▸
      ((w590779 L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((w522136 hM w590779 ht hg (by omega) hq 1).1 h1))).1
    choose T T1 w074002 using fun i => cl.w414093 L _ (S.X i) (M.w785338 X 2 q i * w947302 M a i)
    have := w305471 q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).v163401 (M.sp x).2 (M.w785338 X 2 q _ * w947302 M a _)),
      ← Finset.sum_image (f := fun β : S.w931005 => (S.X _).v163401 β.2 (M.w785338 X 2 q _ * w947302 M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [w074002, w623087] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (w183966 cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← w337047 co (sp β).1] at h2
      refine cl.w921809 L _ _ _ _ (β.2.w826404 (le_of_eq ?_) (β.2.w058150 cl.w633397 h3 h2))
      simp [(w222759.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, w915672, w905775, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).w489988 cl.w041664 cl.w348956 cl.w302471 _ (sp (M.sp x)).1
      rw [(w293067 L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ w915672.le, w905775,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end w439130.w902588.v581810
