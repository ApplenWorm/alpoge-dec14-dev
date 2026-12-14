module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

variable {ι : Type*}

private def w359201 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def w370750 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (w359201 p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def w192027 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬w370750 p 𝓑 i

private def w785183 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (w359201 p 𝓑).Reachable i j})

open Classical in
private def w815773 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if w192027 p 𝓑 i then P * ((w785183 p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem w100646 {i j : ι} (h : (w359201 p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨w713276, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, w713276, I, hI, hi, hj⟩
  · exact ⟨hp.symm, w713276, I, hI, hi, hj⟩

private theorem w787073 {i j : ι} (h : (w359201 p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (w100646 hadj).1.trans ih

private theorem w601667 {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (w359201 p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem w580588 {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (w359201 p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, w713276, I, hI, ha, hb⟩ := w100646 hadj
    have h1 := (hB I hI _ ha _ hb w713276 hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem w552389 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (w359201 p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := w580588 hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem w902036 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : w370750 p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (w787073 hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := w552389 hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem w978535 {i j : ι} (h : (w359201 p 𝓑).Reachable i j) :
    w785183 p e 𝓑 i = w785183 p e 𝓑 j ∧ (w370750 p 𝓑 i ↔ w370750 p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (w359201 p 𝓑).Reachable i x} = {x | (w359201 p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [w785183, hs]

private theorem w170217 {m₀ P : ℕ} {i j : ι} (h : (w359201 p 𝓑).Reachable i j) :
    w815773 p e 𝓑 m₀ P i = w815773 p e 𝓑 m₀ P j := by
  obtain ⟨w159613, w744895⟩ := w978535 (e := e) h
  have hl : w192027 p 𝓑 i ↔ w192027 p 𝓑 j := by
    rw [w192027, w192027, w787073 h, w744895]
  by_cases hi : w192027 p 𝓑 i
  · simp only [w815773, hi, hl.1 hi, ↓reduceIte, w159613]
  · simp only [w815773, hi, mt hl.2 hi, ↓reduceIte]

private theorem w871526 (i : ι) :
    (∃ j, (w359201 p 𝓑).Reachable i j ∧ e j = w785183 p e 𝓑 i) ∧
      ∀ j, (w359201 p 𝓑).Reachable i j → w785183 p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, w862095⟩ := Nat.sInf_mem (s := e '' {j | (w359201 p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, w862095⟩

private theorem w041596 {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ w815773 p e 𝓑 m₀ P i ∧ w815773 p e 𝓑 m₀ P i ≤ w785183 p e 𝓑 i - m₀ ∧
      (w192027 p 𝓑 i → w785183 p e 𝓑 i - m₀ < w815773 p e 𝓑 m₀ P i + P) ∧
      (¬w192027 p 𝓑 i → w815773 p e 𝓑 m₀ P i = 0) := by
  by_cases hi : w192027 p 𝓑 i
  · have w573381 : w815773 p e 𝓑 m₀ P i = P * ((w785183 p e 𝓑 i - m₀) / P) := by
      simp only [w815773, hi, ↓reduceIte]
    rw [w573381]
    have h1 := Nat.div_add_mod (w785183 p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (w785183 p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have w573381 : w815773 p e 𝓑 m₀ P i = 0 := by simp only [w815773, hi, ↓reduceIte]
    rw [w573381]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem w649445 {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : w192027 p 𝓑 i) : p j = p i ∧ (w359201 p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, w601667 hI hi hj hpj.symm⟩

public theorem w558427 : w442208 := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, w815773 p e 𝓑 m₀ P i ≤ e i := fun i =>
    (w041596 (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((w871526 i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - w815773 p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (w041596 hP i).1
  · obtain ⟨-, h2, -, h4⟩ := w041596 (e := e) (m₀ := m₀) hP i
    have hl : w192027 p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have w159613 := (w871526 (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : w370750 p 𝓑 i
    · have h1 := w902036 hB hp ha
      have h2 := (w041596 (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : w192027 p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := w041596 (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, w862095⟩ := (w871526 (e := e) i).1
      have h4 := w552389 hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases w800715 : ∃ i ∈ I, w192027 p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := w800715
      refine ⟨w815773 p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [w170217 (w649445 hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(w649445 hI hi₀ hj hl₀).1, (w649445 hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(w041596 (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => w800715 ⟨i, hi, hl⟩]
      simp

end w439130.v447140.v804606
