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
variable {A : v746865} {σ : w584766} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section w141846
variable {X X' : w467740 A σ} {t : X.v460876 Unit} {t' : X'.v460876 Unit}

def w668941 (v : ρ → ℤ) (t : X.v460876 Unit) : X.v460876 ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem w014600 (v : ρ → ℤ) (t : X.v460876 Unit) :
    w668941 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [w668941, Matrix.mul_apply]

omit [Fintype ρ] in
theorem w197264.w668941 (h : w197264 a X' t' X t) (v : ρ → ℤ) : w197264 a X' (w668941 v t') X (w668941 v t) := by
  rw [w014600, w014600]; exact h.mul _

theorem w771498.w668941 (h : w771498 σ a t) (v : ρ → ℤ) : w771498 σ a (w668941 v t) := by
  rw [w014600]; exact (w771498.mul (by simpa using w363778 σ 1) (w391799 _) h).mono (by simp)

theorem w720908 [DecidableEq ρ] {φ : ℝ} {s : X.v460876 ρ} (h : ∀ j, w197264 a (w467740.top A σ Unit)
    (w668941 (X := w467740.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (w893033 σ Unit φ)) X s) :
    w197264 a (w467740.top A σ ρ) (w893033 σ ρ φ) X s := by
  refine zero_add a ▸ (w197264.w014386 (X := w467740.v754757 fun _ : ρ => w467740.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨w467740.v266291.2 fun _ => v900321 _, ?_⟩).trans' (w197264.v754757 h)
  funext k
  simp [w830422, w270753, w668941, w883114, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end w141846

theorem w762828 (v : ρ → ℤ) (φ : ℝ) :
    w197264 0 (w467740.top A σ Unit) (w668941 (X := w467740.top A σ Unit) v (w893033 σ Unit φ)) (w467740.top A σ ρ)
      (w893033 σ ρ φ) := by
  refine ⟨_, w391799 (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨v900321 _, ?_⟩⟩
  rw [w808132]; funext k; simp [w830422, w668941, w883114, mul_smul, smul_comm _ (w990057 _ _)]

variable {X : κ → w467740 A σ} {X' : κ' → w467740 A σ} {t : ∀ i, (X i).v460876 Unit} {t' : ∀ i, (X' i).v460876 Unit}

def w002935 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).v460876 Unit) : (w467740.v754757 X).v460876 ρ :=
  w270753 fun i => w668941 (v · i) (t i)
abbrev w127307 (ρ : Type) [Fintype ρ] (X : κ → w467740 A σ) : w467740 A σ := (w467740.v754757 X).v678372 (w467740.top A σ ρ)
def w247121 (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).v460876 Unit) : (w127307 ρ X).v460876 ρ :=
  fun J => fromCols (w002935 v t J) (w893033 σ ρ φ J)

theorem w618423 {J : ℕ} {x} :
    x ∈ ((w127307 ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  w509559.trans ((and_iff_left (v900321 _)).trans w467740.v266291)

theorem w085124 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    w197264 0 (w467740.v754757 X) (w002935 v t) (w127307 ρ X) (w247121 φ v t) := w197264.v088443 _ _ _ _

theorem w268176 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    w197264 0 (w467740.top A σ ρ) (w893033 σ ρ φ) (w127307 ρ X) (w247121 φ v t) := w197264.v981642 _ _ _ _

theorem w079557 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    w197264 0 (X i) (w668941 (v · i) (t i)) (w127307 ρ X) (w247121 φ v t) :=
  (w197264.v926054 X _ i).trans (w085124 φ v)

theorem w875387 (φ : ℝ) (v : Matrix ρ κ ℤ) : v359527 (w127307 ρ X) (w247121 φ v t) :=
  (w268176 φ v).v034729 (w748652 φ)

theorem w843891 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : w467740 A σ} {s : Y.v460876 ρ}
    (h : ∀ i, w197264 a (X i) (w668941 (v · i) (t i)) Y s) (h' : w197264 a (w467740.top A σ ρ) (w893033 σ ρ φ) Y s) :
    w197264 a (w127307 ρ X) (w247121 φ v t) Y s := (w197264.v754757 h).v678372 h'

theorem w204033 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, w771498 σ c (t i)) (hc : -c ≤ φ) :
    w197264 0 (w127307 ρ X) (w247121 φ v t) (w467740.top A σ ρ) (w893033 σ ρ (-c)) :=
  w843891 (fun i => ((h i).w668941 _).w688137) ((w088014 (-c) φ).mono (by linarith))

theorem w539022 {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → w197264 a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    w197264 a (w127307 ρ X') (w247121 φ' (v * q) t') (w127307 ρ X) (w247121 φ v t) := by
  refine w843891 (fun i' => ?_) (((w088014 φ φ').mono hφ).trans (w268176 φ v))
  rw [show w668941 ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • w668941 (v · i) (t' i') J by
    funext J; ext j b
    simp only [w668941, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine w197264.v078602 _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using w197264.v665726
  · exact (((w197264.v464556 (w846024 σ _) fun _ => rfl).trans' ((h i i' hq).w668941 _)).trans
      (w079557 φ v i)).mono (by simp)

theorem w062427 [DecidableEq ρ] {X : κ ⊕ ρ → w467740 A σ} {t : ∀ i, (X i).v460876 Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, w197264 0 (X (.inr j)) (t (.inr j)) (w467740.top A σ Unit) (w893033 σ Unit φ))
    (h' : ∀ j, w197264 0 (w467740.top A σ Unit) (w893033 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    w197264 0 (w127307 ρ X) (w247121 φ' (fromCols v 1) t) (w127307 ρ fun i => X (.inl i))
      (w247121 φ v fun i => t (.inl i)) ∧
    w197264 0 (w127307 ρ fun i => X (.inl i)) (w247121 φ v fun i => t (.inl i)) (w127307 ρ X)
      (w247121 φ' (fromCols v 1) t) :=
  ⟨w843891 (Sum.rec (w079557 φ v) fun j =>
      (((h j).w668941 _).trans (w762828 _ φ)).trans (w268176 φ v))
      (((w088014 φ φ').mono (by linarith)).trans (w268176 φ v)),
    w843891 (fun k => w079557 φ' (fromCols v 1) (.inl k))
      (w720908 fun j => ((h' j).w668941 _).trans (w079557 φ' (fromCols v 1) (.inr j)))⟩

theorem w346502 (d : v622112 A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    w503960 σ (w907786 d (w127307 ρ X) (w247121 φ (p * v) t)) (w907786 d (w127307 ρ X) (w247121 φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : w197264 0 (w127307 ρ X) (w247121 φ (p * v) t) (w127307 ρ X) fun J => P * w247121 φ v t J := by
    refine w843891 (fun i => ?_) (w197264.trans ⟨_, w391799 (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨v900321 _, ?_⟩⟩
      ((w268176 φ v).mul fun _ => P))
    · rw [show w668941 ((p * v) · i) (t i) = fun J => P * w668941 (v · i) (t i) J by
        funext J; ext j b; simp [P, w668941, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (w079557 φ v i).mul _
    · rw [w963817, w808132, w808132, _root_.map_smul, ← w963817, hP, v834731]
  refine (hB.w755879 d (w875387 φ _)).trans fun ε hε => ?_
  filter_upwards [w875387 (t := t) φ v, w580555 σ] with J w513829 pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [w907786, d.w587076 ((w127307 ρ X).word J) w513829 (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem w361537 (d : v622112 A) {X : κ ⊕ κ' → w467740 A σ} (t : ∀ i, (X i).v460876 Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    w907786 d (w127307 (ρ ⊕ ρ') X) (w247121 φ (fromBlocks v w 0 v') t) J =
      w907786 d ((w127307 ρ fun i => X (.inl i)).v678372 (w127307 ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (w247121 φ v (fun i => t (.inl i)) J) (fromCols (w002935 w (fun i => t (.inr i)) J) 0) 0
          (w247121 φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine w013190 d e (w999643 ((w127307 ρ _).word J) ((w127307 ρ' _).word J)) (fun x => ?_) ?_
  · rw [w618423, w509559, w618423, w618423]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, w247121, w002935, w270753, w668941, w883114] <;> split_ifs <;> simp_all

end w113337
end w357961
