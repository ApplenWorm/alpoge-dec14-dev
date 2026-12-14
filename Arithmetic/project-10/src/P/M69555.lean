module

public import P.M97063
public import P.M61388

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w801853
variable {R : Type} [CommRing R] {A : Type}

theorem w517662 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → w801853 R A Unit)
    (B : w801853 R A ρ) : ∃ E : w801853 R A ρ, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
      E.eval U = v747052.Sub.v814383 v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold v747052.Sub.v814383
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).w530411 E).map (fromCols (of fun j _ => v j i) 1) (w611291 _), fun M U => ?_⟩
    simp only [w801853.eval]
    rw [v747052.Sub.w182493, v747052.Sub.v117787, hE, Finset.sup_insert, sup_assoc]
    rfl
end w801853

namespace v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem w622294.v633342 {s : Set (T.Sub ι)} (h : T.w622294 s S) (h' : T.w622294 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem w440189 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.w857491 φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.w899563]
  exact w986126 (w919793 φ hS) (w366062 φ (T.w217317 ι))

theorem w711344 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.tow924590.w623087 l A fun _ => T.w247121 φ S) : Tendsto (fun t => T.w282760 (A t) φ) l (𝓝 (T.w282760 S φ)) := by
  refine (ENNReal.tendsto_toReal (w440189 hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.w857491 φ (T.o.pow ι))) h) (fun t => T.w473026 (le t) _)
    fun t => (T.w668624 _ (T.w247121 φ S) _).trans_eq ?_
  rw [w247121, T.w899563]

theorem w559696 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.tow924590.w623087 l (A i) fun _ => T.w247121 φ (B i)) :
    T.tow924590.w623087 l (fun t => v747052.Sub.v814383 v fun i => A i t) fun _ => T.w247121 φ (v747052.Sub.v814383 v B) := by
  refine w924590.w623087.w557168 fun i hi => .w848808 (h i) (.of_forall fun t => ?_)
  refine le_trans (T.w895721 _ ?_) (T.w112482 (of fun j _ => v j i) _ _)
  rw [w247121, v747052.Sub.v732127, ← w956639 φ _ w909028]
  exact sup_le_sup (Finset.le_sup (f := fun i => v747052.Sub.v345744 (fun j => v j i) (B i)) hi)
    ((w369498 φ (T.w944867 _ _ w909028) w909028).2 (v747052.Sub.w458927 _ _))

theorem w727309 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.w282760 (T.o.pow ι ⊓ S) φ = (T.rel S (T.w857491 φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.w857491 φ (T.o.pow ι) ≤ T.o.pow ι := T.w181628 φ hφ _ w909028
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.w857491 φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.w857491 φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.v518576 (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.w961613, T.w961613, e'] at e
  rw [e, ENNReal.toReal_add (w731342 hS) (w440189 ((T.C ι).inf_mem w909028 hS) φ), add_sub_cancel_left,
    w282760]
end v556251

end w357961
