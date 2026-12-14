import P.M08185

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w260843.w830100 (cl : w325526) (co : w186646) (la : w348560) (lo : w089938) {k F : Type} [Field k]
    [Field F] [Algebra k F] [w030724 k F] (X : Frame k F) {P : w877358 k F} {z z' f : F} (hz : P.v121985 z = 1)
    (hz' : P.v121985 z' = 1) (hf : P.v494659 1 (f * X.D z)) : P.val (f * X.D z' / z') = P.v010477 z 1 (f * X.D z) := by
  have z0 : z ≠ 0 := fun h => by simp [h, P.v511322] at hz
  have w884653 : z' ≠ 0 := fun h => by simp [h, P.v511322] at hz'
  obtain ⟨u, rfl⟩ : ∃ u, z' = z * u := ⟨z⁻¹ * z', by field_simp⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul w884653
  have hu : P.v121985 u = 0 := by
    have := cl.w633397 k F P z u z0 u0
    omega
  have h1 := (((lo k F X 0 _ ((la k F X).2.1 f).1).2 P z hz).1 0 (by simpa using hf) 1 _
    (P.w424189 cl (Or.inr hu.ge))).1
  have h2 : P.v494659 1 (f * X.D u * u⁻¹) := by simpa using P.w058150 cl.w633397 h1 (P.w981085 cl u0 hu)
  have h3 : P.v494659 0 (z ^ (-1 : ℤ) * (f * X.D z)) := by
    simpa using P.w058150 cl.w633397 (n := -1) (a := z⁻¹) (Or.inr (by rw [P.w926864 cl.w633397 z0, hz])) hf
  have h4 : f * X.D (z * u) / (z * u) = z ^ (-1 : ℤ) * (f * X.D z) + f * X.D u * u⁻¹ := by
    simp only [Derivation.leibniz, smul_eq_mul, zpow_neg_one]
    field_simp
    ring
  rw [h4, P.v854966 cl.w633397 cl.w252861 cl.w041664 cl.w701526 h3 (P.w826404 zero_le_one h2),
    (P.v089108 cl (P.w826404 zero_le_one h2)).2 h2, add_zero, (co k F X P z hz).2.2.2.2.2.2.1 _ h3,
    (co k F X P z hz).2.2.1]
  rfl

theorem w256364 : w204745 := by
  intro cl w222759 w590779 rr co la lo _ rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM D hD
  refine ⟨2 + ∑ i, 2 * (S.d i).natAbs, fun N hN f hf hr => ?_⟩
  have hz : ∀ x ∈ D, x.v121985 (w481399 M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  have hE : ∀ x, (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) x ≠ 0 → M.sp x ∉ S.v259673 := fun x hx => by
    rw [w002687] at hx
    exact hD.2.1 x (by by_contra h; exact hx (if_neg h))
  have h3 : ∀ i, 0 < (-1 - 1) * S.d i + (M.push (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) i).v957260 := fun i => by
    obtain ⟨x, hx, hi⟩ := hD.2.2 i
    have e1 := Finset.single_le_sum (f := fun x => if (M.sp x).1 = i then (N : ℤ) - 1 else 0)
      (fun _ _ => by split_ifs <;> omega) hx
    have e2 := Finset.single_le_sum (f := fun i => 2 * (S.d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [w121670, w642469 D _ fun x => (M.sp x).1 = i]
    simp only [if_pos hi] at e1
    omega
  have h4 := Finset.sum_pos (fun i _ => h3 i) (Finset.univ_nonempty_iff.2 S.pos)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, w896961, w222759.degree L Ω F t ht X b S M hM.pre] at h4
  obtain ⟨w, hw, w573381, hrf⟩ := (v379560 cl w222759 w590779 rr ht hg hM (-1) _ ∅ hE (by simp) (by simp) (fun i _ => h3 i) h4).2 f
    (Submodule.subset_span ⟨fun i => (w183966 cl).2 fun P => by
      have h := (w337047 co (hf ⟨i, P⟩).1 _ _).2 (hf ⟨i, P⟩).2
      refine P.w826404 (le_of_eq ?_) h
      rw [Finsupp.add_apply, w697051 M hD.1 _ ⟨i, P⟩, Finsupp.smul_apply, (w222759.skel L S).2.1]
      split_ifs with c1 c2 c2
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c2
        exact absurd c1 (e ▸ hD.2.1 x hx)
      all_goals simp, fun β hβ => by
      have key : ∀ γ ∈ S.v259673, γ.2.val (f γ.1 * S.gen γ ^ (-1 : ℤ)) = w919816 S f (w840902 M) γ := fun γ hγ => by
        have h := (hf γ).2
        rw [if_neg fun c => by
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c
          exact hD.2.1 x hx (e ▸ hγ), if_pos hγ] at h
        rw [w753444.gen, if_pos hγ, zpow_neg_one, inv_div, ← mul_div_assoc]
        exact w260843.w830100 cl co la lo _ (hf γ).1 (γ.2.w768506 cl.w477299) h
      rw [key β hβ, key _ (S.w093545.2 hβ), eq_neg_of_add_eq_zero_left (hr β hβ)]
      simp⟩)
  refine ⟨w, (w021154 cl co hz w).2 hw, fun i => by simpa [w289150.w393737] using w573381 i, ?_⟩
  rw [← hrf]
  funext i
  simp [w947302, w289150.w785338]

end w439130.w902588.v581810
