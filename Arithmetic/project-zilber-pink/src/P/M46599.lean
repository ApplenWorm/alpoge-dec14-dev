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
  by_cases hs : s = 0 <;> simp [w412838.w755921, w412838.w343252, v674623, hs]

def w905897 (x : v188849 𝓛.T → 𝓛.v921748 → F) : Prop :=
  ∀ g (p : v188849 (𝓛.l + 1) × 𝓛.w376745), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma w395494 (g : v188849 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma w532754 {n : ℕ} (j : v188849 (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma w518865 (δ : w732442 𝓛) (xl w804753 : 𝓛.w421579) : w905897 (v674623 δ xl w804753) ↔ xl = w804753 := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [v674623, w395494, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, w532754] using this
  · rintro rfl g p
    simp [v674623, w395494, w532754]

lemma w335789 : @w851932 Val.v509967 _ _ (card 𝓛.v921748) fun x : v188849 𝓛.T → 𝓛.v921748 → F => v777704 (w905897 x) := by
  let _ : Val := Val.v509967
  have h := w599661 (T := 𝓛.T) (ι := 𝓛.v921748) <| w624417 (J := v188849 (𝓛.l + 1) × 𝓛.w376745) fun p =>
    w722664 (f := fun y : v188849 𝓛.T × 𝓛.v921748 → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (w843220.v910903 _) (w843220.v910903 _) (w843220.v910903 _) fun a b _ => a = b
  refine w322627 h ?_ fun x => ?_
  · simp only [w412838.v921748, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [w781523]; exact w279204 (by simp [w905897])

lemma w516152 {T s h₀ : ℕ} {ι : Type} {Θ : (v188849 T → ι → F) → w654877} (H : @w851932 Val.v509967 _ _ s Θ) :
    @w851932 Val.v509967 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.v509967
  have h := w256543 (B := Fin h₀) (w673907 (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => w843220.v910903 _)
  refine w322627 h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma w814154 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (v188849 𝓛.T → 𝓛.v921748 → F) → ℤ}
    (H : @w379299 Val.v509967 _ _ _ s α fun i x => (Ψ i x : w654877)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.w342685)
    (hy : 10 * (h₀ + card 𝓛.v921748 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877, @w851932 Val.v509967 _ _ y U ∧ ∀ i, ∃ δ : w732442 𝓛, ∀ xl w804753, U (v674623 δ xl w804753) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * v777704 (xl = w804753) + Ψ i (v674623 δ xl w804753) : ℤ) : w654877) := by
  let _ : Val := Val.v509967
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := v188849 (𝓛.l + 1) × Fin 𝓛.w342685)
    (hD.trans (by simpa using hα))
  let f : (𝓛.v921748 → F) → D ⊕ 𝓛.v921748 → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, w843220 (f · j) := by rintro (a | p) <;> exact w843220.v910903 _
  refine ⟨_, w322627 (w413424 (w516152 (h₀ := h₀) w335789) (w673907 hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl w804753 => ?_⟩
  have w660186 : (fun g => f (v674623 (fun g => Function.extend e (d i g) 0) xl w804753 g)) =
      fun g => Sum.elim (d i g) (v674623 (fun g => Function.extend e (d i g) 0) xl w804753 g) := by
    funext g a; rcases a with a | p
    · simp [f, v674623, e.injective.extend_apply]
    · rfl
  simp only [w660186, hd, w279204 (w518865 _ xl w804753)]
  by_cases h : xl = w804753 <;> simp [h]

end
end w357961.v810778.w545467
