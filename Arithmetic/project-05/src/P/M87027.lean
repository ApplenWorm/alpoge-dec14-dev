module
public import P.M92958

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w699316 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : w864640 (S := S) Λ j = ∅) : ((v382616 S r).symm j).2 = none ∧ Λ ((v382616 S r).symm j).1 = ∅ := by
  constructor
  · by_contra w713276
    have : j ∈ w864640 (S := S) Λ j := by simp [w864640, w713276]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : v382616 S r (l, ((v382616 S r).symm j).2) ∈ w864640 (S := S) Λ j := by simp [w864640, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem w663781 (ω : w473788 ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (v382616 S r (o, none)) = 1) (D : L → L) :
    (w911782 S ω).v080867 (w945867 S ω.g (.inl a)) (v382616 S r (o, none)) x D =
      ω.v080867 a o (fun l => x (v382616 S r (l, none))) D := by
  simp only [w473788.v080867, w911782, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (v382616 S r)]
  simp only [Equiv.symm_apply_apply, w721920, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem w895712 (ω : w473788 ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (v382616 S r (o, none)) = 1) (D : Derivation k L L) :
    (w911782 S ω).v080867 (w945867 S ω.g (.inr (s, j))) (v382616 S r (o, none)) x D =
      x (v382616 S r (o, den s j)) * D (x (v382616 S r (o, v952775 s j))) := by
  simp only [w473788.v080867, w911782, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (v382616 S r)]
  simp only [Equiv.symm_apply_apply]
  have w713276 : ((o, none) : Fin (r + 1) × w408743 S) ≠ (o, v952775 s j) := by simp [v952775]
  rw [Fintype.sum_eq_add (o, none) (o, v952775 s j) w713276]
  · have h1 : (v952775 s j : w408743 S) ≠ none := by simp [v952775]
    simp [w092649, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [w092649, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem w162934 {o : Fin (r + 1)} (ho : x (v382616 S r (o, none)) = 1) (l : Fin (r + 1)) (κ : w408743 S) :
    x (v382616 S r (l, κ)) = x (v382616 S r (l, none)) * x (v382616 S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem w049327 (l : Fin (r + 1)) (s : S) :
    x (v382616 S r (l, some (s, 0))) * x (v382616 S r (l, some (s, 1))) = x (v382616 S r (l, none)) ^ 2 ∧
    x (v382616 S r (l, some (s, 2))) + x (v382616 S r (l, some (s, 0))) = x (v382616 S r (l, none)) ∧
    x (v382616 S r (l, some (s, 2))) * x (v382616 S r (l, some (s, 3))) = x (v382616 S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, v748800, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end w387988.w430892.w064250
