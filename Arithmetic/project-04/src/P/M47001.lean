import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

theorem w429250 : v810778 := by
  intro P h1 h2
  choose ρ hρ hP using h1
  let σ : ℕ → {s : ℕ → ℕ // StrictMono s} := fun k =>
    Nat.rec ⟨id, strictMono_id⟩ (fun k s => ⟨s.1 ∘ ρ k s.1 s.2, s.2.comp (hρ k s.1 s.2)⟩) k
  have step : ∀ k, (σ (k + 1)).1 = (σ k).1 ∘ ρ k (σ k).1 (σ k).2 := fun k => rfl
  have key : ∀ a d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (σ (a + d)).1 = (σ a).1 ∘ τ := by
    intro a d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, he⟩ := ih
      refine ⟨τ ∘ ρ (a + d) (σ (a + d)).1 (σ (a + d)).2, hτ.comp (hρ _ _ _), ?_⟩
      rw [show a + (d + 1) = (a + d) + 1 from rfl, step]
      funext m
      exact congrFun he _
  refine ⟨fun n => (σ (n + 1)).1 n, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    show (σ (n + 1)).1 n < (σ (n + 1 + 1)).1 (n + 1)
    rw [step]
    exact lt_of_lt_of_le ((σ (n + 1)).2 (Nat.lt_succ_self n))
      ((σ (n + 1)).2.monotone ((hρ _ _ _).id_le (n + 1)))
  · intro i
    have hi : P i (σ (i + 1)).1 := by rw [step]; exact hP _ _ _
    choose T hT w706548 using key (i + 1)
    refine h2 i (σ (i + 1)).1 _ (fun n => T (n - i) n) hi ?_ ?_
    · exact Filter.tendsto_atTop_mono (fun n => (hT (n - i)).id_le n) Filter.tendsto_id
    · refine Filter.eventually_atTop.2 ⟨i, fun n hn => ?_⟩
      have h := congrFun (w706548 (n - i)) n
      rw [show i + 1 + (n - i) = n + 1 by omega] at h
      exact h

end w439130.w705092.v651840
