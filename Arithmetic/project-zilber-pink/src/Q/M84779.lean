module
public import Q.M96863

@[expose] public section

namespace w983227
open Finset w552359 w933934 Classical
open W (F)
open Comp (w843220)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def v857391 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma w860225 (h : S j) : v857391 S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma w165958 (h : S i) (h' : S j) (e : v857391 S i = v857391 S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → v857391 S a < v857391 S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra w713276
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne w713276) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end w983227
