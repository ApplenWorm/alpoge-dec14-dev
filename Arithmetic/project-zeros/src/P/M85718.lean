module
public import P.M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

theorem w980097 {A Γ Δ T : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Δ] [Fintype Δ] [Fintype T]
    [Nonempty T] (Z : w131897 → A × Γ) (w512847 : Loc Z) (t : T → A)
    (hinv : ∀ (i : T) (S : Set (A × Γ)), v780494 (fun ω => Z ω ∈ S) = v780494 (fun ω => ((Z ω).1 + t i, (Z ω).2) ∈ S))
    (κ : A → Δ) (φ : T ≃ Δ) {τ : ℝ}
    (hτ : (∑ i, v780494 (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T ≤ τ) (S : Set (Δ × Γ)) :
    |v780494 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
             (∑ c : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S)) / Fintype.card Δ| ≤ τ := by
  classical
  have hloc : ∀ {Θ : Type} (f : A × Γ → Θ), Loc fun ω => f (Z ω) := fun f =>
    v724198.w863886 w512847 (v724198.w307206 ()) (fun z (_ : Unit) => f z)
  have e1 : ∀ c : Δ, v780494 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ w : Δ, v780494 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    v724198.w658072 (hloc fun z => (κ z.1 + c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have e2 : ∀ c : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S) =
      ∑ w : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    v724198.w658072 (hloc fun z => (c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have hsum : ∑ c : Δ, v780494 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ c : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S) := by
    calc ∑ c : Δ, v780494 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S)
        = ∑ c : Δ, ∑ w : Δ, v780494 (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [e1 c]
          refine Finset.sum_congr rfl fun w _ => v724198.w262259 fun ω => ?_
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2.symm ▸ h1, h2⟩
      _ = ∑ w : Δ, ∑ c : Δ, v780494 (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ w : Δ, ∑ c : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          exact Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => rfl)
      _ = ∑ c : Δ, ∑ w : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ c : Δ, v780494 (fun ω => (c, (Z ω).2) ∈ S) :=
          Finset.sum_congr rfl fun c _ => (e2 c).symm
  have w795422 : ∑ i : T, v780494 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S) =
      ∑ c : Δ, v780494 (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) :=
    Fintype.sum_equiv φ _ _ (fun i => rfl)
  have hcard : (Fintype.card T : ℝ) = Fintype.card Δ := by exact_mod_cast Fintype.card_congr φ
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i : T, v780494 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) =
      v780494 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) := fun i =>
    hinv i {z | (κ z.1, z.2) ∈ S}
  have hq : ∀ i : T, |v780494 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
      v780494 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)| ≤
      v780494 (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i) := fun i =>
    (v724198.w672579 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2))
      (fun ω => (κ (Z ω).1 + φ i, (Z ω).2)) (· ∈ S)).trans
      (v724198.w344807 fun ω h h' => h (Prod.ext h' rfl))
  have hconst : ∑ i : T, v780494 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) =
      (Fintype.card T : ℝ) * v780494 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) := by
    rw [← Finset.sum_congr rfl fun i _ => hp i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, ← w795422, ← hcard]
  calc |v780494 (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
        (∑ i : T, v780494 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)) / Fintype.card T|
      = |(∑ i : T, (v780494 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          v780494 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))) / Fintype.card T| := by
        rw [Finset.sum_sub_distrib, hconst]
        congr 1
        field_simp
    _ = |∑ i : T, (v780494 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          v780494 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))| / Fintype.card T := by
        rw [abs_div, abs_of_pos hpos]
    _ ≤ (∑ i : T, |v780494 (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          v780494 (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)|) / Fintype.card T := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ i : T, v780494 (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T := by
        gcongr with i
        exact hq i
    _ ≤ τ := hτ

end w883580.Field
