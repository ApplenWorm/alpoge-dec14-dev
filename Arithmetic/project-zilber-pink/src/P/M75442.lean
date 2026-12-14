module
public import P.M69257
public import P.M14601
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701

variable {p n H N' : ℕ} {v : ℤ}

theorem w393282 (x : w647231 H N') : 0 ≤ w379500 x := by
  unfold w379500 w299036 w492915
  positivity

theorem w513151 (x : w647231 H N') : 0 ≤ w379500 x + H * w430884 x := by
  have e : w379500 x + H * w430884 x = w299036 x + H * w556993 x := by unfold w379500 w430884; ring
  rw [e]
  unfold w299036 w556993
  positivity

theorem w897470 (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : w647231 H N') :
    |w * w430884 x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := w142634 (H := H) hN x
  obtain ⟨w277002, w747348⟩ := w316403 (H := H) hN x
  have hY : |w430884 x| ≤ N' := by
    unfold w430884
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem w260961 (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    v780494 (fun o => w258373 H N' o < K ∨ (M : ℤ) ≤ w258373 H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, w651203⟩ := w800425 hH hN
  have e : (fun o => w258373 H N' o < K ∨ (M : ℤ) ≤ w258373 H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← w651203]
    simp only [w136914]
    apply propext
    omega
  rw [e, w063112.w134808 hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold w932335.v780494
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert w959511 (N := H * N') K M)

theorem w088347 (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    v780494 (fun o => P (w258373 H N' o + H * w752671 N' o)) = v780494 (fun o => P (w258373 H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := w610700 hH hN
  obtain ⟨X, hX, w651203⟩ := w800425 hH hN
  have hloc : Loc (fun o => P (w258373 H N' o)) := by
    rw [← w651203]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← w428642 g hloc]
  have e : ∀ o, w258373 H N' o + H * w752671 N' o = w258373 H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem w592715 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (w573381 : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    v780494 (fun o => ¬ w675726 p n H N' v (w886509 (w627510 H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have w068227 : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have w291978 : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have w747348 : v780494 (fun o => ¬ (0 ≤ w158220 v (w886509 (w627510 H N') o) ∧
      w158220 v (w886509 (w627510 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (v724198.w344807 ?_)
      (w260961 hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [w850013 hH hN o]
    have hw := abs_le.mp (w897470 hN w573381 (w886509 (w627510 H N') o))
    have hU := w393282 (w886509 (w627510 H N') o)
    unfold w158220 at ho
    generalize v * w430884 (w886509 (w627510 H N') o) = w at ho hw
    generalize w379500 (w886509 (w627510 H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have w583709 : v780494 (fun o => ¬ (0 ≤ w158220 (v + p) (w886509 (w627510 H N') o) ∧
      w158220 (v + p) (w886509 (w627510 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := w088347 hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (v724198.w344807 ?_) (hs.trans_le
      (w260961 hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [w850013 hH hN o, w613399 (H := H) hN o]
    have e : w158220 (v + p) (w886509 (w627510 H N') o) = (w379500 (w886509 (w627510 H N') o) +
        H * w430884 (w886509 (w627510 H N') o)) + (v + p - H) * w430884 (w886509 (w627510 H N') o) := by
      unfold w158220
      ring
    rw [e] at ho
    have hw := abs_le.mp (w897470 hN w291978 (w886509 (w627510 H N') o))
    have hU := w513151 (w886509 (w627510 H N') o)
    generalize (v + p - H) * w430884 (w886509 (w627510 H N') o) = w at ho hw
    generalize w379500 (w886509 (w627510 H N') o) + H * w430884 (w886509 (w627510 H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (v724198.w268309 ?_) ((add_le_add w747348 w583709).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have w595136 : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at w068227 ⊢
    generalize H * N' = N at w068227 ⊢
    generalize p ^ (n + 1) = Q at w068227 ⊢
    omega
  have w152520 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have w812651 : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) w595136.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end w883580
