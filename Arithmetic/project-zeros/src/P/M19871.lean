module
public import P.M08298
import P.M80661
import P.M62551
import P.M94734
import P.M50030
import P.M94947
import P.M13429
import P.M12605

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w419774

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem w907959 {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : w131897 → ∀ α, Θ α} (hV : w369767 V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, w578199⟩ := w380137.w731748 ((w834876 (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (w205776 g (fun ω => V ω b)) (I b : Set v642603) := w578199 b
  have h2 : DependsOn (w205776 g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset v642603) : Set v642603) := by
    intro ω ω' h
    funext β
    exact w578199 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (w188743 h1 h2 hdisj).w205776 g⁻¹
  rwa [← w063112.w514767, ← w063112.w514767, inv_mul_cancel] at hi

private theorem w334964 {Θ : Type} (Z : w131897 → Θ) : w831599 Z (0 : w.A.M.F) = 0 :=
  w894829.w340780 (w140289 Z).1 (w140289 Z).2 (w140289 Z).1.zero (fun v _ => le_rfl) (w206583 _).ge

theorem w675183 (y : σ → w.A.M.F) (X : w131897 → ∀ α, Γ α) (U : w131897 → ∀ α, Φ α)
    (w651203 : w369767 fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).v463997 = 0 ∧ v050344 (fun ω => (X ω α, U ω α)) (y α)) :
    w831599 X (w381257 Finset.univ y) = w381257 Finset.univ fun α => w831599 (fun ω => X ω α) (y α) := by
  classical
  have hV := (w834876 (E := fun α ω => (X ω α, U ω α))).1 w651203
  set z : σ → w.A.M.F := fun α => w831599 (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, w704569 (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have w328037 : ∀ α, w521195 (y α) ∧ v050344 (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨w755866 w.A.prod (hy α).1, (hy α).2⟩
  have w830813 : ∀ α, w521195 (z α) ∧ v050344 (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨w755866 w.A.prod (v155653.w457976 _ (hy α).1), (v155653.w348128 _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, w691230, -⟩ := w525773 hV.2 w328037
  obtain ⟨K', hK', w933559, w441762⟩ := w525773 hV.2 w830813
  have key : ∀ s : Finset σ, w831599 (fun ω (β : s) => X ω β) (w381257 s y) = w381257 s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [w381257] using w334964 (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [w665105 hK hb (fun i _ => w691230 i), w665105 hK' hb (fun i _ => w933559 i)]
      have hc : w831599 (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ w381257 s y) =
          w831599 (v908891 (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ w381257 s y) := by
        refine w542026 (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        w907959 w651203 hb
      have hfix : v050344 (fun ω (β : s) => (X ω β, U ω β)) (w381257 s y) := by
        intro g hg
        rw [w093033]
        exact w352282.w660159 fun β hβ =>
          ((w328037 β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := w137064 hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (w328037 b).2 hfix (w328037 b).1 (w830813 b).1
      have hpr : w962033 (w831599 (fun ω (β : s) => X ω β) (w381257 s y)) = 0 := by
        rw [ih]
        exact (w999140 _).1 (w441762 _ ((w115140.w862102 hK').w381257 fun i _ => w933559 i))
      rw [hpr, show w225675 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine w542026 (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end w920300.v477383.w419774
