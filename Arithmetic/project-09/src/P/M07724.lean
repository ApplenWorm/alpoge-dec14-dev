module
public import P.M00728
public import P.M88142

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755

open w439130.V.w564828.w772755 (v333374 v452639)
open w439130.V.w564828.w772755.v452639 (w475415 w121886)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def w324024 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (w475415 v x '' {p | p.1 < j})

private def w448809 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, w475415 v x ⟨j, a⟩ ∈ w324024 v x j

private theorem w223313 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : w475415 v x p ∈ w324024 v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem w638754 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    w324024 v x j ≤ w324024 v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem w374635 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ w324024 v x j) :
    (fun l => v b (y l)) ∈ w324024 v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have w908846 : (fun l => v b (w475415 v x ⟨m, a⟩ l)) = w475415 v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [w475415, w121886]
    rw [w908846]
    exact w223313 v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (w324024 v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have w728137 : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [w728137]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (w638754 v x (Nat.le_succ j) hy'))

private theorem w597587 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : w448809 v x j) : w448809 v x (j + 1) := by
  intro a
  have w908846 : w475415 v x ⟨j + 1, a⟩ = fun l => v (a 0) (w475415 v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [w475415, w121886]
  rw [w908846]
  exact w374635 v x (a 0) (h _)

private theorem w112321 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : w448809 v x j) (hjk : j ≤ k) : w448809 v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact w597587 v x ih

private theorem w164974 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : w448809 v x j) : w324024 v x (j + 1) ≤ w324024 v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact w223313 v x _ hlt
  · exact h a

private theorem w262283 (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (w475415 v x)) = ⊤) {j : ℕ} (h : w448809 v x j) :
    w324024 v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → w324024 v x k ≤ w324024 v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (w164974 v x (w112321 v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (w223313 v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem w359374 [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (w475415 v x)) = ⊤) (j : ℕ) :
    w324024 v x j = ⊤ ∨ j ≤ Module.finrank K (w324024 v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : w448809 v x j
    · left
      have hmono := w638754 v x (Nat.le_succ j)
      rw [w262283 v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : w324024 v x j < w324024 v x (j + 1) := by
        refine lt_of_le_of_ne (w638754 v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact w223313 v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem w321027 [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (w475415 v x)) = ⊤) : w324024 v x (card τ) = ⊤ := by
  rcases w359374 v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (w324024 v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem w191507 : w671460 := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, w557112⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (w475415 v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => w475415 v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr w557112))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent K (w475415 v x '' {p | p.1 < card τ})
  have w578022 : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, w477261]
    exact (w321027 v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli w578022)
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ w475415 v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => v333374 (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end w439130.V.w214750.w772755
