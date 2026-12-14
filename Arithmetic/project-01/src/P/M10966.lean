import P.M45289
import P.M75287
import P.M75913
import P.M07098
set_option autoImplicit false

open MvPolynomial

namespace w675311.E
open w895061

theorem w680449 : v119115 → w990209 → w498183 := fun o _ N n d a b e e' A L J _ _ _ ι Z G i w512847 _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := w176604.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact w223354 q (fun m => ⟨(h m).1, fun j => ⟨int w512847 ((h m).2 j).1, int w512847 ((h m).2 j).2⟩⟩) ψ hψ
  have w857491 : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : v288669 N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have w942729 : w802996 (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift w512847 (h1 u).1.2
    have z := on.2 _ (v105279 i w512847 h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * v015178 G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, w399324]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ w857491 φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => v105279 i w512847 ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift w512847 (c1 l S).2.2
  refine ⟨w942729, γ₀, e₀, (o.w679575 N n a b e' A J G γ₀ w942729 nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine w857491 φ m hl (w684590 (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (v105279 i w512847 h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (v105279 i w512847 h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, w676888.v472061 o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (w857491 φ m hl)

end w675311.E
