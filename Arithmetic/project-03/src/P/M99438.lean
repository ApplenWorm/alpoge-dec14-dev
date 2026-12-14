module
public import P.M60411

@[expose] public section

namespace w439130.w611278.v160468

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem w772770 (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ w709580 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem w385075 (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem w193676 (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ w709580 R x c, IsUnit τ ∧ τ * v ∈ w709580 R x c := by
  have w573381 : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction w573381 using Algebra.adjoin_induction with
  | mem v w573381 =>
    rcases w573381 with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, w772770 x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact w772770 x a c
    · refine ⟨_, w772770 x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact w772770 x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ w573381 hw =>
    obtain ⟨τ, hτ, w210116, w509497⟩ := w573381
    obtain ⟨σ, hσ, w831213, w688636⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, w210116.mul w831213, ?_⟩
    convert add_mem (mul_mem hσ w509497) (mul_mem hτ w688636) using 1
    ring
  | mul v w _ _ w573381 hw =>
    obtain ⟨τ, hτ, w210116, w509497⟩ := w573381
    obtain ⟨σ, hσ, w831213, w688636⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, w210116.mul w831213, ?_⟩
    convert mul_mem w509497 w688636 using 1
    ring

private theorem w649057 (x : C → Kˣ) (c c' : C) (v : K)
    (w573381 : v ∈ w709580 R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ w709580 R x c' := by
  have hr := w772770 (R := R) x c c'
  unfold w709580 at w573381
  induction w573381 using Algebra.adjoin_induction with
  | mem v w573381 =>
    obtain ⟨a, rfl⟩ := w573381
    exact ⟨1, by rw [pow_one, w385075]; exact w772770 x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ w573381 hw =>
    obtain ⟨M, hM⟩ := w573381
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ w573381 hw =>
    obtain ⟨M, hM⟩ := w573381
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem w995982 : w713984 :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => w193676 x o ho htop c v,
      fun c c' v w573381 => w649057 x c c' v w573381⟩

end w439130.w611278.v160468
