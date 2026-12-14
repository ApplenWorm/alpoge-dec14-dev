import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w932055 : w556550 := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf w513829
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.w093986 E hE.w755921.1
  have w415444 := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.v259673 := fun β h => (Finset.mem_filter.mp (hE.w755921.1 h)).1
  obtain ⟨u, hu, v, w573381, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.w093986 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact w415444 γ 1 (M.ring T.w537204.w482450 γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.w093545.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine w415444 γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (w513829 γ) fun h => ?_
      have := w513829 _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.w140320 L Ω F t₀ hB X b S M hM.pre γ
        (S.w093545.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact w952185 (w015222 (.mulRight Ω u) (fun a h => w173369 (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (w015222 (.mulRight Ω v) (fun a h => w173369 (by exact ⟨a, h, v, w573381, rfl⟩)) ht)

end w439130.w893729.Loc
