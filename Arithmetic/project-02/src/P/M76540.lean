import P.M04669

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w583836 : w748449 := by
  intro cl co la en w321856 k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd w713276
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.v121985 (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, v048733 X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (v229450 ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := w321856 k F X f _ _ _ (w713276.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', w681963, h'⟩ => ?_⟩
  have w613781 : ∀ P ∈ D ∪ D', v383891 X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, w681963 P (by simpa [c] using hP)]
  have w693447 : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, w066881⟩ := e1 n e _ r q τ (fun P h => if_pos h) w613781 w693447 h
  obtain ⟨m', w197437, w934913⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) w613781 w693447 h'
  have ap : ∀ g, v048733 X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, v056009 X n (v048733 X f) g = v056009 X n a' g + (-u) • v056009 X n a g := fun g => by
    simp only [v056009, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, v325187 X n (if P ∈ D then z P else z' P) P i (v056009 X n (v048733 X f) g) = _ :=
    fun P hP i g => by rw [li, ← w399998 X co (hz P hP), map_add, map_smul, w399998, w399998, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, w613781, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (w197437 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [w066881, w934913, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

end w439130.w902588.v581810
