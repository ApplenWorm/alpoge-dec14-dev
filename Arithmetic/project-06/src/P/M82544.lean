import P.M08444
import P.M85533
import P.M68426

noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w147868 w568198 w093005 w307856 w913770 w858058 w775501 w174619)

private theorem w125452 {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : w300491 p σ (v129527 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ w783971 p K (m + 1) k' r := by
  let v : v973332 (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : v129527 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w174619 (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

private theorem w979499 {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ) (j : Fin s) :
    w754248 p n (w126728 n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      w307856 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (w699046 u) (Sum.inr ((j, ()), 1)) := by
  simp [w754248, w126728, w307856, w913770]

theorem w182520 : w654932 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have w121855 : 1 ≤ w093005 k := by
      have w376869 := Nat.one_le_pow 8 k hk
      unfold w093005
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      w125452 p (w080701.w702044 p) m (w093005 k) w121855 (w754248 p (m + 1) (w126728 (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [w979499]
    exact w775501 ι Empty Unit n s k hn τ Empty.elim (w699046 u) p j () a G

end w439130.w906888.w735106
