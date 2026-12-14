module
public import P.M41975
public import P.M77547

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w121554 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (o : w131897) : 0 ≤ w136914 X o ∧ w136914 X o < q := by
  unfold w136914
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem w356265 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (w573381 : |v| ≤ 3 * H) (o : w131897) :
    w932078 H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨w575353, r1⟩ := w121554 (v724479 H 0) o
  obtain ⟨a0, a1⟩ := w121554 (v724479 N' 1) o
  obtain ⟨w277002, w747348⟩ := w121554 (v724479 N' 2) o
  have w152520 : (0 : ℤ) ≤ H := by positivity
  have hY : |w136914 (v724479 N' 2) o - w136914 (v724479 N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have w482259 : |v * (w136914 (v724479 N' 2) o - w136914 (v724479 N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul w573381 hY (abs_nonneg _) (by positivity)
  have w627908 : (H : ℤ) * w136914 (v724479 N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le w152520
  have w283239 : 0 ≤ (H : ℤ) * w136914 (v724479 N' 1) o := mul_nonneg w152520 a0
  obtain ⟨l1, w079641⟩ := abs_le.mp w482259
  rw [Finset.mem_Icc]
  unfold w932078 w258373 w752671
  push_cast
  constructor <;> nlinarith

theorem w878489 {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def w674324 (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem w110065 {p n c : ℕ} [NeZero p] : Function.Injective (w674324 p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have w573381 : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [w674324] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (w573381 _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (w573381 _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [w674324] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem w443948 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : w000129 H N') → Fin (w855532.size (m : v642603))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (w000129 H N') fun m => w855532.size m]
  unfold w000129
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [v558972] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [v558972] at this), Finset.prod_singleton]
  have e0 : w855532.size (v558972 H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : w855532.size (v558972 N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : w855532.size (v558972 N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem w151757 (H N' : ℕ) (v : ℤ) : Loc (w932078 H N' v) := by
  have h0 : Loc (v724479 H 0) := ⟨_, w542097 H 0⟩
  have h1 : Loc (v724479 N' 1) := ⟨_, w542097 N' 1⟩
  have h2 : Loc (v724479 N' 2) := ⟨_, w542097 N' 2⟩
  exact v724198.w863886 h0 (v724198.w863886 h1 h2 Prod.mk)
    (fun r w141433 => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((w141433.1.val : ℕ) : ℤ)) + v * (((w141433.2.val : ℕ) : ℤ) - ((w141433.1.val : ℕ) : ℤ)))

theorem w749034 {K : Type} [Field K] (W : w058570 K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : w131897 → ℤ} (w512847 : Loc Z)
    (w796781 : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : w131897 → ZMod (p ^ (n + 1))} {R : w131897 → Fin c} (w120792 : Loc (v908891 E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (w242663 : 0 ≤ τ) (w554030 : (v780494 fun o => Z o ≠ w674324 p n c (E o, R o)) ≤ τ) :
    dist (w851296 W Z) (w851296 W (v908891 E R)) ≤ 2 * w001460 τ (2 * Real.log (H * N') + 2) := by
  have w737203 : w131897 := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E w737203, R w737203)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have w463900 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := w444771 (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine w460648 W w512847 w120792 (w674324 p n c) (Function.invFun (w674324 p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ w796781 (fun _ => Finset.mem_univ _) w242663
    w554030 ?_ (w463900 _ (w878489 hM)) (w463900 _ ?_)
  · refine (v724198.w344807 fun o h1 h2 => h1 ?_).trans w554030
    rw [h2]
    exact (Function.leftInverse_invFun w110065 (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end w883580
