module
public import P.M72248

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w566639 {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : w364020 lam (rename Fin.castSucc p) = p := by
  unfold w364020
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem w077560 {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
    (hmono : ∀ a k k', k ≤ k' → Q k a → Q k' a) (h : ∀ a ∈ t, ∃ k, Q k a) :
    ∃ K, ∀ a ∈ t, Q K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b t hb ih =>
    obtain ⟨K, hK⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨k, hk⟩ := h b (Finset.mem_insert_self b t)
    refine ⟨max K k, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hmono _ _ _ (le_max_right _ _) hk
    · exact hmono _ _ _ (le_max_left _ _) (hK c hc)

private theorem w795625 {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem w873178 : w454138 := by
  intro hsep hchar w353262 w577065 n ρ w436464 hI
  classical
  obtain ⟨P, w083501, w942290⟩ := hchar n (Ideal.ofList (ρ ++ w436464)) hI
  have hPprime : P.IsPrime := w083501.1.1
  have hIP : Ideal.ofList (ρ ++ w436464) ≤ P := w083501.1.2
  obtain ⟨s, hs⟩ := w353262 n P hPprime w942290
  obtain ⟨σ, w775050, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ w436464)) P w083501
  obtain ⟨w365541, w831067, w995967, w719038, w200063, w531585, -⟩ := id hs
  have w026508 : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left w436464 hf))
  obtain ⟨k, hk⟩ := w077560 ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => w795625 hle h)
    (fun f hf => w577065 n P s hs f (w026508 f (List.mem_toFinset.1 hf)))
  have w708653 : ∀ e ∈ s.equations, w364020 s.w192970 e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact w831067
    · exact w995967 x hx
  obtain ⟨N, hN⟩ := w077560
    (insert s.w381559 (s.others.image s.w470166))
    (fun N e => (σ * w364020 s.w192970 e) ^ N ∈ Ideal.ofList (ρ ++ w436464))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (w708653 e (by simpa [w866350.equations] using he)))
  set M := pderiv (Fin.last n) s.w381559 * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with w963605
  have hΔ : w364020 s.w192970 Δ =
      (w364020 s.w192970 (s.leading * s.denominator) ^ (k + 1) *
        (w364020 s.w192970 s.discriminant * w364020 s.w192970 M)) * σ := by
    simp only [w963605, map_mul, map_pow, w566639]
    ring
  have hderiv : w364020 s.w192970 (pderiv (Fin.last n) s.w381559) ∉ P := by
    intro h
    apply w531585
    rw [← w365541.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ w831067) (P.mul_mem_left _ h)
  have w293929 : w364020 s.w192970 (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim w719038 w200063
  have w529297 : w364020 s.w192970 M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact w200063 (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, w365541, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := w795625 (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [w963605]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [w866350.equations] using he)
    have hrw : w364020 s.w192970 Δ ^ N * w364020 s.w192970 e ^ N =
        (w364020 s.w192970 (s.leading * s.denominator) ^ (k + 1) *
          (w364020 s.w192970 s.discriminant * w364020 s.w192970 M)) ^ N *
        (σ * w364020 s.w192970 e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact w293929 (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact w531585 h
        · exact w529297 h
    · exact w775050 h

end w439130.w611278
