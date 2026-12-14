module

public import P.M42605

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w920300.w502244.w894803.w978668

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

section Carry
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem w073549 (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    w563677 e a (w137891 e 1 c b) d π = w563677 e a b d π := by
  simp only [w563677, w121026]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem w099739 (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    w563677 e a (e.w011110 b) (e.w011110 d) π = w563677 e a b d π := by
  simp [w563677, w561867.w011110, w540703 e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem w011218 {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(w563677 e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : w563677 e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def w502445 (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  w137891 e 1 (fun π => if π ∈ s then -w563677 e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem w356486 (a : ℕ) (b : Box M) (d : Box m) : w502445 e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -w563677 e a b d π else 0) = 0 := by
    funext π
    simp
  rw [w502445, this, w370426]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem w764882 (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    w502445 e a (insert π s) b d =
      w128631 e π (fun c => -w563677 e a c.1 c.2 π) (w502445 e a s b d) d := by
  unfold w128631 w502445
  rw [w451117]
  congr 1
  funext π'
  simp only [Pi.add_apply, w471835, w099739, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem w839634 (a : ℕ) (b : Box M) (d : Box m) :
    w502445 e a Finset.univ b d = w137891 e 1 (fun π => -w563677 e a b d π) b := by
  simp [w502445]

end Carry

section Loop
variable {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : w561867 Pl w776805 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem w454785 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.w514595 sc (M α) (st' α)) (y₀ : w889322 w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : w131897 → Box M} {X : w131897 → Box m} (w611673 : w369767 (v908891 A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * w176568 (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (v908891 (fun o => e.w011110 (A o)) (fun o => e.w011110 (X o))) ≤ sc.G) (s : Finset Pl) :
    w369767 (v908891 (fun o => w502445 e a s (A o) (X o)) X) ∧
      dist ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y A ⊞₂ (w062687 1 e.w011110 y₀).Y X)
        ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y (fun o => w502445 e a s (A o) (X o)) ⊞₂
          (w062687 1 e.w011110 y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [w356486, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact w611673
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => w502445 e a (insert π s) (A o) (X o)) =
        fun o => w128631 e π (fun c => -w563677 e a c.1 c.2 π) (w502445 e a s (A o) (X o)) (X o) :=
      funext fun o => w764882 e a hπ (A o) (X o)
    rw [heq]
    refine ⟨w535478 e hu π _, ?_⟩
    have w974735 : (fun o => e.w011110 (w502445 e a s (A o) (X o))) = fun o => e.w011110 (A o) :=
      funext fun o => w471835 e _ _
    have w837062 : H (v908891 (fun o => e.w011110 (w502445 e a s (A o) (X o))) (fun o => e.w011110 (X o))) ≤ sc.G := by
      rw [w974735]
      exact hH
    have step := w781863 e J' y₀ hu π (fun c => -w563677 e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact w011218 e ha c.1 c.2 π) (hM π) w837062
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y A ⊞₂ (w062687 1 e.w011110 y₀).Y X)
      ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y (fun o => w502445 e a s (A o) (X o)) ⊞₂
          (w062687 1 e.w011110 y₀).Y X)
      ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y
          (fun o => w128631 e π (fun c => -w563677 e a c.1 c.2 π) (w502445 e a s (A o) (X o)) (X o)) ⊞₂
          (w062687 1 e.w011110 y₀).Y X), hδ π]

end Loop
end w920300.w502244.w894803
