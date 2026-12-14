module
public import P.M48164
public import P.M01626

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w672673
open w883580 w357961 w357961.w080701 w903466

private theorem w243924 {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem w626563 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

private theorem w310736 {A B C D : w131897 → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    v780494 A ≤ v780494 B + v780494 C + v780494 D := by
  unfold v780494
  calc w682678.real {o | A o} ≤ w682678.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ w682678.real ({o | B o} ∪ {o | C o}) + w682678.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem w500764 {Q q : ℕ} (w071167 : q ≤ Q) :
    ((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card * 2 ≤ q * q := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hj : ∀ j ∈ Finset.range q, (∑ i ∈ Finset.range Q, if Q ≤ i + j then 1 else 0) = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.card_filter]
    have e : (Finset.range Q).filter (fun i => Q ≤ i + j) = Finset.Ico (Q - j) Q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hj, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem w664886 {Q q : ℕ} [NeZero Q] [NeZero q] (w071167 : q ≤ Q) {Z : w131897 → ZMod Q × ZMod q}
    (w512847 : w369767 Z) : v780494 (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := w063112.w744597 (w512847.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, v780494 (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [w063112.w262259 (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), w512847.2, Fintype.card_prod,
      ZMod.card, ZMod.card]
    · push_cast; rfl
    · intro o
      simp only [Function.comp, hf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext ?_ ?_
        · rw [← h1, ZMod.natCast_zmod_val]
        · rw [← h2, ZMod.natCast_zmod_val]
      · intro h
        rw [h]
        exact ⟨ZMod.val_cast_of_lt hc.1, ZMod.val_cast_of_lt hc.2⟩
  refine (le_of_eq e).trans ?_
  rw [Finset.sum_congr rfl fun c hc' => hc c (Finset.mem_filter.1 hc').1, Finset.sum_const, nsmul_eq_mul]
  have hk : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast w500764 w071167
  have w772288 : (q : ℝ) ≤ Q := by exact_mod_cast w071167
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem w895511 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : w131897 → ∀ α, ZMod (Q α)} {X : w131897 → ∀ α, ZMod (q α)} (hU : w369767 (v908891 A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : w131897 → σ → ZMod m, w369767 (v908891 E E') ∧
      (∀ α, v780494 (fun o => E o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, v780494 (fun o => E' o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, v780494 (fun o => E o α + E' o α ≠ w398963 m (fun o' => ((w961946 (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have w190203 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w307765 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have w551961 : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (w190203 α).le
    linarith [hm α]
  have w125084 : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, w190203 α, w551961 α]
  have w071167 : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, w307765 α, w551961 α]
  have w314907 : ∀ α, m ≤ q α := fun α => by exact_mod_cast w125084 α
  have w131729 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast w071167 α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (w190203 α)]; linarith [hm α]
  have w959584 : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (w190203 α) (w071167 α)).trans (hbq α)
  obtain ⟨F, F', K, K', w315701, hA, hX⟩ :=
    v265048.w781077 hU (m := m) (fun α => (w314907 α).trans (w131729 α)) w314907
  obtain ⟨w379302, w232266, hI⟩ := w250976.1 w315701
  have hP : w369767 (v908891 F F') := w250976.2 ⟨w063112.w812984 w379302, w063112.w812984 w232266,
    hI.mono (w063112.w918754 F K) (w063112.w918754 F' K')⟩
  have hw : ∀ α, v780494 (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have w512847 : w369767 (fun o => (A o α, X o α)) := w369767.comp hU (w904530 g hg)
    refine (w664886 (w131729 α) w512847).trans ?_
    rw [div_le_iff₀ (by linarith [w307765 α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (w626563 ?_).trans ((hA α).trans ((w959584 α).trans (by linarith [w551961 α])))
    intro o ho he
    have w681963 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (w243924 w681963).symm
  · refine (w626563 ?_).trans ((hX α).trans ((hbq α).trans (by linarith [w551961 α])))
    intro o ho he
    have w681963 : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (w243924 w681963).symm
  · refine (w310736 (B := fun o => w136914 (fun o => A o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => w136914 (fun o => X o α) o ≠ w136914 (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have w860464 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (w131729 α))
      have w573381 : (w961946 (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((w961946 (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [w573381, Nat.cast_add, Int.cast_add, w243924 w860464, w243924 h2']
    · linarith [hA α, hX α, hw α, w959584 α, hbq α, w551961 α]

end w920300.v359527.w672673
