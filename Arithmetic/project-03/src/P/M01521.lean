module

public import P.M98904
public import P.M68977

@[expose] public section

open Filter Topology

namespace w357961.w075803
namespace w913560
variable {R : w913560} {Q Q' : (ℕ → ℕ) → Prop}

def w597018 (R : w913560) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.w072617, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace w597018

theorem mono (h : R.w597018 Q) (imp : ∀ P, Q P → Q' P) : R.w597018 Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem v873474 (h : R.w597018 Q) (h' : R.w597018 Q') : R.w597018 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem v586705 (h : ∀ P, Q P) : R.w597018 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem v817128 {p : Prop} (h : p → R.w597018 Q) : R.w597018 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact v586705 fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.w597018 (Q t)) :
    R.w597018 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact v586705 fun _ => isEmptyElim
  obtain ⟨item, w069986⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, w072617, sub⟩ := R.w169341 (fun m => A (item m)) fun m => hA _
  refine ⟨_, w072617, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := w069986 t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem v142819 {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.w597018 (Q t)) :
    R.w597018 fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem w284972 (h : R.w597018 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, w247121, w072617, sub⟩ := R.w169341 (fun _ => A) fun _ => hA
  refine ⟨𝒢, w247121, w072617, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end w597018

theorem w240990 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.w113581, q p) : R.w597018 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.w245861.1 h).and R.w450365, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, w508728.eventually_ge_atTop 1] with i hi w513829
  have prime : (P i).Prime := (R.w164950 hi.2 w513829).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem w163475 : R.w597018 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i := ⟨_, R.w450365, fun _ h => h⟩

theorem w280348 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) : (v921748.fin P).v364617 R := by
  have w513829 := w508728 (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, w513829] with i hi w513829 using (R.w164950 hi w513829).1.two_le
  · filter_upwards [h, w513829] with i hi w513829
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [v921748.u, w220534, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.w164950 hi w513829).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem w650190 : R.w597018 fun P => (v921748.fin P).v364617 R := w163475.mono fun _ => w280348

end w913560
end w357961.w075803
