import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w928499 : w458306 := by
  intro hA w611545 hT hV hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i ha ha' hF
  obtain ⟨v₀⟩ : Nonempty S.ι := S.pos
  have red := (hR L Ω F t ht hg X b S M hM).2
  have w502884 : ∀ n : ℤ, 1 ≤ n → v885827 b.1 (w460837 X n b.1) (X.R n 0) := fun n hn => ((red n v₀).2.2.2.1 hn).1
  obtain ⟨hτ, hball, -⟩ := hT Ω F F b.1 _ _ _ _ (w502884 a (by omega)) (w502884 a' (by omega))
  have hS : v885827 b.1 (w145199 b.1 (w460837 X a b.1) (w460837 X a' b.1) (X.R a 0) (X.R a' 0)) (w744042 X a a' i) := by
    obtain ⟨r, s, e, e', he, -, hon⟩ := (hA.norm Ω (F ⊗[Ω] F) F b.1).sub _ _ (w744042 X a a' i) hτ inf_le_left
    refine ⟨r, e, he, fun x => ?_⟩
    have := hon (Fin.append x 0)
    rw [Fin.sum_univ_add] at this
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at this
    rw [this]
    refine le_antisymm (Finset.sup_le fun m _ => ?_) (Finset.sup_le fun m _ => ?_)
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · rw [Fin.append_left]
        exact Finset.le_sup (f := fun m => b.1 (x m)) (Finset.mem_univ m)
      · simp
    · simpa using Finset.le_sup (f := fun m => b.1 (Fin.append x (0 : Fin s → Ω) m)) (Finset.mem_univ (Fin.castAdd s m))
  obtain ⟨hq, hpre⟩ := (hA.norm Ω (F ⊗[Ω] F) F b.1).w799526 _ (w656176 X.D i) _ hS
  rw [hF] at hq hpre
  obtain ⟨r, e, c, he, hon, w434639, hd⟩ := (hA.norm Ω F F b.1).common _ _ _ (w502884 (a + a' + i) (by omega)) hq
  have mem : ∀ l, c l • e l ∈ X.R (a + a' + i) 0 := fun l =>
    Submodule.smul_mem _ _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)
  have lead : ∀ l, ∃ s ∈ w112121 X b.1 a a' i, w656176 X.D i s = c l • e l := fun l => by
    obtain ⟨s, hs, h₁, h₂⟩ := hpre _ (mem l)
    exact ⟨s, ⟨hball s hs.1 (h₂.trans (w843165 w434639 l)).le, hs.2⟩, h₁⟩
  refine ⟨r, e, c, ⟨he, hon, fun l => ⟨fun h => ?_, ?_⟩, lead⟩, hd⟩
  · exact (w942553 w434639).ne_zero l (by simp [h])
  · obtain ⟨s, hs, h₁⟩ := lead l
    rw [← w122085 hon (c l) l, (w611545 L Ω F t ht hg X b S M hM).2.2.2.1 _ (by omega) _ (mem l), ← h₁]
    refine Finset.sup_le fun v _ => (hV L Ω F t ht hg X b S M hM a a' i v).1 s (w651942 ?_ ?_ hs.1) hs.2
    · exact fun q hq => (((red a v).2.2.2.1 (by omega)).2 q hq.1).trans hq.2
    · exact fun q hq => (((red a' v).2.2.2.1 (by omega)).2 q hq.1).trans hq.2

end w439130.w902588.v878938
