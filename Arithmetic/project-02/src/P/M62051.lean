module
public import P.M25885
public import P.M27579
import all P.M27579

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain w351061
open w439130.V.w618655

namespace w439130.w250134

theorem w984183.w417423 {G : ℕ → ℕ} (hG : w767388 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : w984183 E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (w081924 : ∀ v s t, N v (s + t) ≤ N v s + N v t) (w239453 : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      w707386 E Λ N ((w126701 G b : ℕ) * ((discr F).natAbs : ℝ) ^ w126701 G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (w546288 h)
  have w681542 : finrank F E = m := by simpa using Module.finrank_eq_card_basis (w546288 h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, w721131, w473756, w579527⟩ :=
    w453766.w453585 hG hd (w681542 ▸ hm) (w336329 h w081924 w239453) (w214045 h)
      (w419890 h)
  subst w681542
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, w473756, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ w477401 E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := w721131 a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right w579527 (w149828 w081924 w239453 v _)

end w439130.w250134
