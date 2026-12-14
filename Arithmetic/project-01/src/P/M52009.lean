import P.M05916
import P.M37434
set_option autoImplicit false

namespace w341306

theorem w562742 : w219229 → w227496 := by
  intro desc k K _ _ _ _ p m τ s m0 s0 w416359
  obtain ⟨M, f, w085608, hσ, e⟩ := w442963.norm (K := K) s0
  choose σ hσ using hσ
  refine ⟨m * (M.card + 1), f, w085608, fun O Z h => ?_⟩
  obtain ⟨w848696, e₀⟩ := w442963.ext (L := AlgebraicClosure K) O
  have n : ∀ i, s * algebraMap K _ (v122109 τ i) ≠ 0 := fun i => mul_ne_zero s0 ((map_ne_zero _).2 (Fin.cases one_ne_zero w416359 i))
  have c : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (w848696.comap (g : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun g => by
    rw [← e₀]
    ext x
    show g (algebraMap K _ x) ∈ w848696 ↔ algebraMap K _ x ∈ w848696
    rw [g.commutes]
  have : Finite {t // t ∈ M} := M.finite_toSet
  obtain ⟨ρ, fr, hρ⟩ := desc k K (AlgebraicClosure K) (Fin (p + 1) ⊕ {t // t ∈ M}) p m O Z τ
    (Sum.elim (fun _ => w848696) fun t => w848696.comap (σ t.1 t.2 : AlgebraicClosure K →+* AlgebraicClosure K))
    (Sum.elim (fun i => s * algebraMap K _ (v122109 τ i)) fun _ => s * algebraMap K _ (v122109 τ 0)) m0 (by
      rintro (i | t)
      exacts [⟨e₀, n i, h _ e₀ i⟩, ⟨c _, n 0, h _ (c _) 0⟩])
  refine ⟨ρ, fr, fun i => ?_⟩
  have a : s * algebraMap K _ (v122109 τ i) * algebraMap K _ ρ ^ m ∈ w848696 := hρ (.inl i)
  have b := w442963.pm w848696 (algebraMap K _ ρ ^ m) M fun t ht => by
    have q : σ t ht (s * algebraMap K _ 1 * algebraMap K _ ρ ^ m) ∈ w848696 := hρ (.inr ⟨t, ht⟩)
    rwa [map_one, mul_one, map_mul, map_pow, AlgEquiv.commutes, hσ] at q
  rw [← e₀]
  show algebraMap K (AlgebraicClosure K) _ ∈ w848696
  rw [map_mul, map_mul, map_pow, e, pow_mul, pow_succ]
  convert neg_mem (mul_mem a b) using 1
  ring

end w341306
