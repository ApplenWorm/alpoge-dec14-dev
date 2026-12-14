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
  suffices h : ∀ s : Finset κ, ∃ E : w801853 R A ρ, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => v747052.Sub.v345744 (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (w611291 _)
        (.w530411 (e i) E),
      fun M U => by
        rw [w801853.eval, w801853.eval, v747052.Sub.w182493, v747052.Sub.v117787, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end w801853

namespace v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem w622294.v633342 {s : Set (T.Sub ι)} (h : T.w622294 s S) (h' : T.w622294 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem w440189 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.w857491 φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.w899563]
  exact w986126 (T.w830435 φ S hS) (w366062 φ (T.w217317 ι))

theorem w711344 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.tow924590.w623087 l A fun _ => T.w247121 φ S) : Tendsto (fun t => T.w282760 (A t) φ) l (𝓝 (T.w282760 S φ)) := by
  refine (ENNReal.tendsto_toReal (w440189 hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.w857491 φ (T.o.pow ι)))).add h)
    (fun t => T.w473026 (le t) _) fun t => (T.w668624 _ (T.w247121 φ S) _).trans ?_)
  rw [w247121, T.w899563, add_comm]

theorem w559696 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.tow924590.w623087 l (A i) fun _ => T.w247121 φ (B i)) :
    T.tow924590.w623087 l (fun t => v747052.Sub.v814383 v fun i => A i t) fun _ => T.w247121 φ (v747052.Sub.v814383 v B) := by
  refine w924590.w623087.w557168 (s := Finset.univ)
    (F := fun i t => v747052.Sub.v345744 (fun j => v j i) (A i t)) fun i _ => ?_
  refine (w924590.w623087.w848808 (A := fun t => v747052.Sub.v345744 (fun j => v j i) (A i t))
    (B := fun _ => v747052.Sub.v345744 (fun j => v j i) (T.w247121 φ (B i))) (h i) (.of_forall fun t =>
      (T.w399684 _ _ _).le.trans (T.w895721 _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show v747052.Sub.v345744 (fun j => v j i) (B i ⊔ T.w857491 φ (T.o.pow Unit)) ≤ v747052.Sub.v814383 v B ⊔ T.w857491 φ (T.o.pow ι)
  rw [w972527, w943659 φ (by simpa only [w972527] using (w909028 : T.o.pow Unit ∈ T.C Unit))]
  refine (v747052.Sub.v732127 _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => v747052.Sub.v345744 (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine v747052.Sub.v186788.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := v747052.Sub.w972515.1 hx
  exact v747052.Sub.v998217.2 fun k => (T.w857491 φ T.o).1.smul_mem (v k i) hw

theorem w727309 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.w282760 (T.o.pow ι ⊓ S) φ = (T.rel S (T.w857491 φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.w857491 φ O ≤ O := T.w181628 φ hφ _ w909028
  have hc : S ⊓ O ⊓ (S ⊓ T.w857491 φ O) = S ⊓ O ⊓ T.w857491 φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.w857491 φ O) = T.rel S O + T.rel (O ⊓ S) (T.w857491 φ O) := by
    rw [← T.w961613 S (T.w857491 φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.w961613,
      inf_comm O S, T.v518576 hc]
  rw [w282760, split, ENNReal.toReal_add (w731342 hS) (w440189 ((T.C ι).inf_mem w909028 hS) φ)]
  ring
end v556251

end w357961
