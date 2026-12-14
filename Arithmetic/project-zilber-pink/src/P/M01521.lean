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
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem v873474 (h : R.w597018 Q) (h' : R.w597018 Q') : R.w597018 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem v586705 (h : ∀ P, Q P) : R.w597018 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem v817128 {p : Prop} (h : p → R.w597018 Q) : R.w597018 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact v586705 fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.w597018 (Q t)) :
    R.w597018 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact v586705 fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, w660186⟩ := R.w169341 (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (w660186 m)).mono fun i hi => hi.2 _ hi.1)

theorem v142819 {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.w597018 (Q t)) :
    R.w597018 fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem w284972 (h : R.w597018 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, w054873, h𝒢, w660186⟩ := R.w169341 (fun _ => A) fun _ => hA
  exact ⟨𝒢, w054873, h𝒢, fun P hP => hQ P ((hP.and (w660186 0)).mono fun i hi => hi.2 _ hi.1)⟩
end w597018

theorem w240990 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.w113581, q p) : R.w597018 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.w072617, p.2.Prime := R.w450365.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.w245861.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem w163475 : R.w597018 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i :=
  ⟨_, R.w450365, fun _ hP => hP⟩

theorem w280348 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) : (v921748.fin P).v364617 R := by
  have w513829 := w508728 (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => v921748.noConfusion h'⟩
  filter_upwards [h, w513829] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.w164950 hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have w754179 : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [v921748.u, w220534, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem w650190 : R.w597018 fun P => (v921748.fin P).v364617 R := w163475.mono fun _ => w280348

end w913560
end w357961.w075803
