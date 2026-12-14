import P.M33215

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w826001 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

theorem w618697 {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, w093809 q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

theorem w411651 : w959861 := by
  intro hKc w430520 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs w993658 J z ρ u g τ γ q w513829 hH p _ hpq w225853
  obtain ⟨z', hz'⟩ := w618697 q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (w080701.w702044 p) n k
      (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) τ γ
      (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, w532567⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs w993658 J z ρ u g τ γ w513829 hH p j (by omega) b hb
      exact w430520 ι φ n s k hn J z u τ q p hpq (w665140 n k γ j) b hle z' hz'
        (w225853 z' hz' _ (w826001 p _ n (w093005 k) _ _ _ _ (by omega : j + 1 ≤ s) w532567))
  exact key s le_rfl

end w439130.E.w735106
