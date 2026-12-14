import P.M74614
import P.M30620
import P.M87789

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ}

def w825032 (t : Option (w574215 g)) (x : Fin g → ℝ) : ℂ :=
  t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def w769181 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : w340506 (Fin g))
    (t : Option (w574215 g)) : ℂ :=
  v902823 Ω a (w825032 t)

noncomputable def w283965 (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (w574215 g) →
    w340506 (Fin g)) : ℂ :=
  (of fun s t => w769181 Ω (A s) t).det

noncomputable def w855666 (b : v892385 (Fin g) M) : ℂ :=
  w244397 (w903786 (w680086 b).1 ⬝ᵥ w903786 (w680086 b).2)

@[ext] structure v697191 (g M : ℕ) where
  map : v892385 (Fin g) M → v892385 (Fin g) M
  phase : v892385 (Fin g) M → ℂ
  surjective : Function.Surjective map
  w033751 : ∀ b, phase b ^ (4 * M ^ 2) = 1
  w537560 : ∀ χ, w134742 χ → w134742 (map ∘ χ)

namespace v697191

variable (s : v697191 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : v892385 (Fin g) M) : ℂ :=
  s.phase b * w667951 M Ω (s.map b)

noncomputable def v489398 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * w593078 M Ω (s.map ∘ f)) ^ 4

def w891620 (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ w667951 M Ω = c • s.null W ∧
  (fun f => w593078 M Ω f ^ 4) = c ^ (4 * w277345 g) • s.v489398 W

def v223920 : Prop :=
  (∀ Ω, w021954 Ω → ∃ W, w021954 W ∧ s.w891620 Ω W) ∧ ∀ W, w021954 W → ∃ Ω,
  w021954 Ω ∧ s.w891620 Ω W

end v697191

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w681752 (t : Option (w574215 g)) : w668776 (w825032 t) := by
  cases t with
  | none => exact w751397 (none : Option (Fin g))
  | some p =>
    intro x
    have h := w999173 (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [w825032, single_mulVec, w903786, dotProduct, Function.update_apply] using h

theorem w396817 (a : w340506 (Fin g)) (t : Option (w574215 g)) : w769181 Ω a t =
    ∑' l, (t.elim 1 fun p => w356441 a l p.1.1 * w356441 a l p.1.2) * term Ω a l := by
  rw [w769181, w669498]
  refine tsum_congr fun l => ?_
  cases t <;> simp [w825032, w356441]

theorem w279448 (h : Ω.IsSymm) (a : w340506 (Fin g)) :
    w769181 Ω a none = w498431 Ω a := by
  rw [w396817, ← w766430 h, w754681]
  rfl

theorem w215449 (a : w340506 (Fin g)) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) (t : Option (w574215 g)) :
    w769181 Ω (a + w099752 l) t = w244397 ((l.1 ⬝ᵥ l.2 : ℤ) + w040172 a
      (w099752 l)) * w769181 Ω a t := by
  rw [w396817, w396817, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => w356441 a n p.1.1 * w356441 a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : w356441 (a + w099752 l) n = w356441 a (n + l.1) := by
    funext i; simp [w356441, w099752]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + w099752 l).1 i) ⬝ᵥ w903786
    (a + w099752 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + w040172 a (w099752 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ w903786 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, w040172, w903786, w099752, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← w928827, ← add_assoc,
    w928827 _ (2 * _),
    w487193, mul_one, add_left_comm]

theorem w351552 {R : ℕ} (hR : R ≠ 0) (h : w034953 (1 / R) Ω) (a : w340506 (Fin g))
    (t : Option (w574215 g)) : ‖w769181 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : w652623 R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, w463381] using h1
  have h2 := k.w570533 (w681752 t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [w769181] using h2

theorem w864774 (b : v892385 (Fin g) M) : w855666 b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [w855666, w244397, ← exp_nat_mul, ← w487193 (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)),
    w244397]
  congr 1
  simp only [dotProduct, w903786, w680086]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem w689619 (b : v892385 (Fin g) M) :
    w667951 M Ω b = w855666 b * w767398 Ω (w680086 b) none := by
  rw [w754681, w667951, w304546, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = w356441 (w680086 b) l := by
    funext j; simp [w356441, w680086]
  simp only [e]
  rw [Option.elim_none, one_mul, w855666, term, ← w928827, w244397, mul_add, mul_add,
    add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, w356441, w903786, w680086, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem w360781 (h : Ω.IsSymm) (b : v892385 (Fin g) M) :
    w667951 M Ω b = w855666 b * w498431 Ω (w680086 b) := by
  rw [w689619, w766430 h]

private theorem w759734 (h : w021954 Ω) (b : v892385 (Fin g) M)
    (p : w574215 g) :
    w424508 M Ω b p = w855666 b * w769181 Ω (w680086 b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ w629181 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [w629181, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((w636529 h.2 (w629181 p) (w680086 b)).const_mul
    (w855666 b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [w424508, w689619, h1, w396817,
    Option.elim_some]
  field_simp

theorem w282201 (h : w021954 Ω) (f : Frame g M) :
    w593078 M Ω f = (∏ i, w855666 (f i)) * w283965 Ω fun i =>
      w680086 (f i) := by
  rw [w593078, w283965, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [w360781 h.1, w279448 h.1]
  | some p => simp [w759734 h]

end w595962

end
