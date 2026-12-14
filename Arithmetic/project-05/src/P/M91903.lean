module
public import P.M04600

@[expose] public section

namespace w439130.w409989.w451509

namespace w137027

theorem w646906 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem w032020 {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ w890740 z (m + i) := by
  rw [w646906]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem w742538 (w328243 : w863441) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ w653881 m = g) ↔ w543644 z g m := by
  have e := w032020 H
  have e0 : Squarefree m ↔ w890740 z m := by simpa using e 0 (Nat.zero_le g)
  rw [w328243 m g hg, w543644, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem w096161 (P Q B : ℕ → Prop) (N : ℕ) (h : ∀ m, ¬ B m → P m → Q m) :
    {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard + {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} ⊆
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m} := by
    rintro m ⟨h1, h2, hP⟩
    by_cases hB : B m
    · exact Or.inr ⟨h1, h2, hB⟩
    · exact Or.inl ⟨h1, h2, h m hB hP⟩
  have hfin : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}).Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.elim (fun h => h.2.1) fun h => h.2.1
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

end w137027

open w137027 in
theorem w065867 : w137027 := by
  intro w328243 w657095 z g N hz hg
  set B : ℕ → Prop := fun m => ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i
  have h1 := w096161 (fun m => Squarefree m ∧ w653881 m = g) (w543644 z g) B N
    fun m hB hP => (w742538 w328243 hg hB).1 hP
  have h2 := w096161 (w543644 z g) (fun m => Squarefree m ∧ w653881 m = g) B N
    fun m hB hP => (w742538 w328243 hg hB).2 hP
  have hB := w657095 z g N hz
  have c1 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ w543644 z g m}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h1
  have c2 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ w543644 z g m}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end w439130.w409989.w451509
