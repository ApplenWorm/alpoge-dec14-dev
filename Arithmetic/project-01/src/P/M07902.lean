import P.M50898
import P.M76942
import P.M18345

noncomputable section

open MvPolynomial

namespace w341306

theorem w946669 : w711768 → w661825 → w449748 := fun w582664 st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, w626790, hj⟩ := w792351.field T
  obtain ⟨S, s1, s2, w624511⟩ := w784715.v738330 (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : w276638 n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → w966096 O (w596710 y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (w596710 y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG w942729 => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : w276638 n d → F, w596710 y = map j G := ⟨_, w784715.v489398 (hG.map j)⟩
  obtain ⟨q, w246276, a, a'⟩ := w624511 F y
  obtain ⟨γ, h⟩ := hs q w246276 y (fun O hO => (hj O hO).elim fun i w070244 =>
    ⟨map i G, by rw [map_map, w070244, e], ((w582664 n _ G).2.2.2.2.2.1 _ i).2.2.2.2 w942729⟩) a a'
  rw [e, map_map, w626790] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 w246276, h⟩⟩

end w341306
