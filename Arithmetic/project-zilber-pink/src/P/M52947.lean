module
public import P.M39212

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w668174

theorem w959417 (s : Finset Nat.Primes) (u : ℤ) :
    ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ ≤ Real.log |(u : ℝ)| :=
  sum_le_hasSum s (fun ℓ _ => by positivity)
    (by simpa only [mul_comm (Real.log _)] using w000981 u)

theorem w534353 {s : Finset Nat.Primes} {u : ℤ}
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) :
    ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ = Real.log |(u : ℝ)| :=
  (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by
    simp [padicValInt.eq_zero_of_not_dvd fun hd => hℓ (hs ℓ hd)]).unique
    (by simpa only [mul_comm (Real.log _)] using w000981 u)

theorem w938316 {u : ℤ} (hu : u ≠ 0) : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
  ((Set.finite_le_nat u.natAbs).preimage Subtype.val_injective.injOn).subset fun _ hℓ =>
    Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)

theorem w824617 (ℓ : Nat.Primes) {u u' D : ℤ} (hD : D ≠ 0)
    (h : ∀ m, m ∣ u → m ∣ u' → m ∣ D)
    (le : padicValInt ℓ u ≤ padicValInt ℓ u') : padicValInt ℓ u ≤ padicValInt ℓ D := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  exact ((padicValInt_dvd_iff _ _).1
    (h _ (padicValInt_dvd _) ((padicValInt_dvd_iff _ _).2 (.inr le)))).resolve_left hD

theorem w495577 {k : ℕ} {u : Fin k → ℤ} (hu : ∀ v, u v ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ B ∧
      ∀ m, m ∣ u v → m ∣ u w → m ∣ D) :
    ∃ 𝔓 𝔔 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Disjoint (𝔓 v) (𝔔 v) ∧ (∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u v ↔ ℓ ∈ 𝔓 v ∨ ℓ ∈ 𝔔 v) ∧
      ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (u v) * Real.log ℓ ≤ k * B := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨fun _ => ∅, fun _ => ∅, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  choose a ha using fun ℓ : Nat.Primes => Finite.exists_max fun v => padicValInt ℓ (u v)
  let P : Fin k → Finset Nat.Primes := fun v => (w938316 (hu v)).toFinset
  refine ⟨fun v => (P v).filter (a · = v), fun v => (P v).filter (a · ≠ v),
    fun v w hvw => Finset.disjoint_left.2 fun ℓ w573381 hw => hvw ((Finset.mem_filter.1 w573381).2.symm.trans
      (Finset.mem_filter.1 hw).2), fun v => ⟨Finset.disjoint_filter.2 fun _ _ h₁ h₂ => h₂ h₁,
    fun ℓ => by
      simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      tauto, ?_⟩⟩
  rw [← Finset.sum_fiberwise (s := (P v).filter (a · ≠ v)) (g := a)]
  refine (Finset.sum_le_sum fun w _ => ?_).trans (b := ∑ _w : Fin k, B) (by simp)
  rcases eq_or_ne w v with rfl | hwv
  · simpa [Finset.filter_filter] using hB
  obtain ⟨D, hD, w634891, w058356⟩ := h hwv.symm
  refine (Finset.sum_le_sum fun ℓ hℓ => ?_).trans ((w959417 _ D).trans w634891)
  gcongr
  exact w824617 ℓ hD w058356 ((Finset.mem_filter.1 hℓ).2 ▸ ha ℓ v)

theorem w588497 {a b a' b' m : ℤ} {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (h : m ∣ a * p.1 + b * p.2)
    (h' : m ∣ a' * p.1 + b' * p.2) : m ∣ a * b' - b * a' := by
  obtain ⟨x, y, hxy⟩ := hp
  rw [show a * b' - b * a' =
      (a * p.1 + b * p.2) * (x * b' - y * a') + (a' * p.1 + b' * p.2) * (y * a - x * b) by
    linear_combination (-(a * b' - b * a')) * hxy]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

end w668174
end w357961
