module

public import P.M36468
public import P.M88508

@[expose] public section

namespace w357961.v810778.w545467
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
variable {𝓛 : w412838}

abbrev w732442 (𝓛 : w412838) := v188849 𝓛.T → v188849 (𝓛.l + 1) × Fin 𝓛.w342685 → F

def v674623 (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) : v188849 𝓛.T → 𝓛.v921748 → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else w804753) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def w395860 (δ : w732442 𝓛) (a : v188849 𝓛.T × Fin 𝓛.w342685) : w689164 (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma w028228 (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) : (fun a => 𝓛.w343252 (v674623 δ xl w804753) (a.1, .inr a.2)) = w395860 δ := rfl

lemma w015909 (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) (s : F) : 𝓛.w755921 s (v674623 δ xl w804753) = if s = 0 then xl else w804753 := by
  funext g p
  simp [w412838.w755921, w412838.w343252, v674623]

def w905897 (x : v188849 𝓛.T → 𝓛.v921748 → F) : Prop :=
  ∀ g (p : v188849 (𝓛.l + 1) × 𝓛.w376745), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma w518865 (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) : w905897 (v674623 δ xl w804753) ↔ xl = w804753 := by
  have ht : ∀ j : v188849 (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : v188849 (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [v674623, ht] using this
  · rintro rfl g p
    simp [v674623, ht]

lemma w335789 : @w851932 Val.v509967 _ _ (card 𝓛.v921748) fun x : v188849 𝓛.T → 𝓛.v921748 → F => v777704 (w905897 x) := by
  let _ := Val.v509967
  refine w322627 (w599661 (w624417 fun p : v188849 (𝓛.l + 1) × 𝓛.w376745 =>
    w722664 (w843220.v910903 (0, (p.1, .inl p.2))) (w843220.v910903 (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (w843220.v910903 (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [w781523, add_zero, w905897]

lemma w516152 {T s h₀ : ℕ} {ι : Type} {Θ : (v188849 T → ι → F) → w654877} (H : @w851932 Val.v509967 _ _ s Θ) :
    @w851932 Val.v509967 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.v509967
  refine w322627 (w256543 (B := Fin h₀) (w673907 (f := fun x i => x (.inl i)) H fun _ => w843220.v910903 _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma w814154 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (v188849 𝓛.T → 𝓛.v921748 → F) → ℤ}
    (H : @w379299 Val.v509967 _ _ _ s α fun i x => (Ψ i x : w654877)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.w342685)
    (hy : 10 * (h₀ + card 𝓛.v921748 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, @w851932 Val.v509967 _ _ y U ∧ ∀ i, ∃ δ : w732442 𝓛, ∀ xl w804753, U (v674623 δ xl w804753) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * v777704 (xl = w804753) + Ψ i (v674623 δ xl w804753) : ℤ) : w654877) := by
  let _ := Val.v509967
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := v188849 (𝓛.l + 1) × Fin 𝓛.w342685)
    (by simpa using hD.trans hα)
  have w925393 := w673907 (f := fun x : 𝓛.v921748 → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact w843220.v910903 _)
  refine ⟨_, w322627 (w413424 (w516152 (h₀ := h₀) w335789) w925393) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl w804753 => ?_⟩⟩
  have e : ∀ g a, v674623 (fun g => Function.extend em (d i g) 0) xl w804753 g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, w518865]
  by_cases q : xl = w804753 <;> simp [q]

end
end w357961.v810778.w545467
