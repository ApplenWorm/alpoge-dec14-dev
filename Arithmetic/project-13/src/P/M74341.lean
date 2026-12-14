module

public import P.M52287

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w113337
open v746865 v747052.Sub Matrix
variable {A : v746865} {σ : w584766} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section w141846
variable {X X' : w467740 A σ} {t : X.v460876 Unit} {t' : X'.v460876 Unit}

def w668941 (v : ρ → ℤ) (t : X.v460876 Unit) : X.v460876 ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem w014600 (v : ρ → ℤ) (t : X.v460876 Unit) : w668941 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [w668941, Matrix.mul_apply]

omit [Fintype ρ] in
theorem w197264.w668941 (h : w197264 a X' t' X t) (v : ρ → ℤ) : w197264 a X' (w668941 v t') X (w668941 v t) := by
  simpa only [w014600] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem w771498.w668941 (h : w771498 σ a t) (v : ρ → ℤ) : w771498 σ a (w668941 v t) := by
  simpa only [w014600, zero_add] using (w391799 (of fun j (_ : Unit) => (v j : ℚ))).mul (w363778 σ _) h

theorem w762828 (v : ρ → ℤ) (φ : ℝ) :
    w197264 0 (w467740.top A σ Unit) (w668941 (X := w467740.top A σ Unit) v (w893033 σ Unit φ)) (w467740.top A σ ρ) (w893033 σ ρ φ) := by
  refine ⟨_, w391799 (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨v900321 _, ?_⟩⟩
  rw [w014600, w963817, w808132, w808132, _root_.map_smul]

theorem w720908 [DecidableEq ρ] {φ : ℝ} {s : X.v460876 ρ} (h : ∀ j, w197264 a (w467740.top A σ Unit)
    (w668941 (X := w467740.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (w893033 σ Unit φ)) X s) :
    w197264 a (w467740.top A σ ρ) (w893033 σ ρ φ) X s := by
  let col (j : ρ) := w668941 (X := w467740.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (w893033 σ Unit φ)
  have one : ∀ j, w197264 0 (w467740.top A σ ρ) (fun J => col j J * w996693 ℚ fun _ : Unit => j) (w467740.top A σ Unit) (col j) :=
    fun j => .w014386 (fun _ _ => j) fun J x _ => ⟨v900321 _, by rw [w963817, w491894]⟩
  have sum := w197264.v078602 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, w668941, w893033, w996693, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end w141846

variable {X : κ → w467740 A σ} {X' : κ' → w467740 A σ} {t : ∀ i, (X i).v460876 Unit} {t' : ∀ i, (X' i).v460876 Unit}

def w002935 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).v460876 Unit) : (w467740.v754757 X).v460876 ρ := w270753 fun i => w668941 (v · i) (t i)
abbrev w127307 (ρ : Type) [Fintype ρ] (X : κ → w467740 A σ) : w467740 A σ := (w467740.v754757 X).v678372 (w467740.top A σ ρ)
def w247121 (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).v460876 Unit) : (w127307 ρ X).v460876 ρ :=
  fun J => fromCols (w002935 v t J) (w893033 σ ρ φ J)

theorem w618423 {J : ℕ} {x} :
    x ∈ ((w127307 ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (v900321 _)).trans w467740.v266291

theorem w085124 (φ : ℝ) (v : Matrix ρ κ ℤ) : w197264 0 (w467740.v754757 X) (w002935 v t) (w127307 ρ X) (w247121 φ v t) :=
  .v088443 _ (w467740.top A σ ρ) _ _
theorem w268176 (φ : ℝ) (v : Matrix ρ κ ℤ) : w197264 0 (w467740.top A σ ρ) (w893033 σ ρ φ) (w127307 ρ X) (w247121 φ v t) :=
  .v981642 _ (w467740.top A σ ρ) _ _
theorem w079557 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    w197264 0 (X i) (w668941 (v · i) (t i)) (w127307 ρ X) (w247121 φ v t) :=
  (w197264.v926054 X (fun i => w668941 (v · i) (t i)) i).trans (w085124 φ v)
theorem w875387 (φ : ℝ) (v : Matrix ρ κ ℤ) : v359527 (w127307 ρ X) (w247121 φ v t) := (w268176 φ v).v034729 (w748652 φ)

theorem w843891 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : w467740 A σ} {s : Y.v460876 ρ}
    (h : ∀ i, w197264 a (X i) (w668941 (v · i) (t i)) Y s) (h' : w197264 a (w467740.top A σ ρ) (w893033 σ ρ φ) Y s) :
    w197264 a (w127307 ρ X) (w247121 φ v t) Y s :=
  (w197264.v754757 h).v678372 h'

theorem w204033 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, w771498 σ c (t i)) (hc : -c ≤ φ) :
    w197264 0 (w127307 ρ X) (w247121 φ v t) (w467740.top A σ ρ) (w893033 σ ρ (-c)) :=
  w843891 (fun i => ((h i).w668941 _).w688137) ((w088014 _ _).mono (by linarith))

theorem w539022 {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → w197264 a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    w197264 a (w127307 ρ X') (w247121 φ' (v * q) t') (w127307 ρ X) (w247121 φ v t) := by
  refine w843891 (fun i' => ?_) (((w088014 φ φ').mono hφ).trans (w268176 φ v))
  have term : ∀ i, w197264 a (X' i') (fun J => (q i i' : ℚ) • w668941 (v · i) (t' i') J) (w127307 ρ X) (w247121 φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using w197264.v665726
    · have := (w197264.v464556 (w846024 σ (q i i')) fun _ => rfl).trans' ((h i i' hq).w668941 (v · i))
      rw [zero_add] at this
      exact this.trans (w079557 φ v i)
  convert w197264.v078602 Finset.univ term using 2 with J
  ext j k
  simp [w668941, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem w062427 [DecidableEq ρ] {X : κ ⊕ ρ → w467740 A σ} {t : ∀ i, (X i).v460876 Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, w197264 0 (X (.inr j)) (t (.inr j)) (w467740.top A σ Unit) (w893033 σ Unit φ))
    (h' : ∀ j, w197264 0 (w467740.top A σ Unit) (w893033 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    w197264 0 (w127307 ρ X) (w247121 φ' (fromCols v 1) t) (w127307 ρ fun i => X (.inl i)) (w247121 φ v fun i => t (.inl i)) ∧
    w197264 0 (w127307 ρ fun i => X (.inl i)) (w247121 φ v fun i => t (.inl i)) (w127307 ρ X) (w247121 φ' (fromCols v 1) t) := by
  refine ⟨w843891 ?_ (((w088014 φ φ').mono (by linarith)).trans (w268176 φ v)),
    w843891 (fun i => w079557 φ' (fromCols v 1) (.inl i))
      (w720908 fun j => ((h' j).w668941 _).trans (w079557 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact w079557 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).w668941 _).trans (w762828 _ φ)).trans (w268176 φ v)

theorem w346502 (d : v622112 A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    w503960 σ (w907786 d (w127307 ρ X) (w247121 φ (p * v) t)) (w907786 d (w127307 ρ X) (w247121 φ v t)) := by
  have le : w197264 0 (w127307 ρ X) (w247121 φ (p * v) t) (w127307 ρ X) fun J => w837720 ℚ p * w247121 φ v t J := by
    refine w843891 (fun i => .trans (.v712382 fun J => ?_) ((w079557 φ v i).mul fun _ => w837720 ℚ p))
      (.trans ⟨_, w391799 (w837720 ℚ p'), .of_forall fun J x _ => ⟨v900321 _, ?_⟩⟩
        ((w268176 φ v).mul fun _ => w837720 ℚ p))
    · ext j k
      simp [w668941, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : w837720 ℚ p * w837720 ℚ p' = 1 := by
        rw [w837720, w837720, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [w963817, w808132, w808132, _root_.map_smul, w240270, this, v834731]
  have w512079 : (w837720 ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.w755879 d (w875387 φ _)).trans fun ε hε => ?_
  filter_upwards [w875387 (t := t) φ v, w027654 σ 0 hε] with J full w513829
  rw [w907786, d.w587076 ((w127307 ρ X).word J) full (w512079 ▸ one_ne_zero), w512079]
  simpa [w907786] using w513829

theorem w361537 (d : v622112 A) {X : κ ⊕ κ' → w467740 A σ} (t : ∀ i, (X i).v460876 Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    w907786 d (w127307 (ρ ⊕ ρ') X) (w247121 φ (fromBlocks v w 0 v') t) J =
      w907786 d ((w127307 ρ fun i => X (.inl i)).v678372 (w127307 ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (w247121 φ v (fun i => t (.inl i)) J) (fromCols (w002935 w (fun i => t (.inr i)) J) 0) 0
          (w247121 φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine w013190 d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (w467740.word _ J) (fun x => ?_) ?_
  · refine w618423.trans (Sum.forall.trans (w509559.trans ?_).symm)
    exact and_congr (w618423 (X := fun i => X (.inl i))) (w618423 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [w247121, w002935, w270753, w668941, w883114]

end w113337
end w357961
