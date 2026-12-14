module

public import P.M82504
import P.M59365
import P.M21759
import P.M63307
import P.M70864
import P.M26407
import P.M88747
import P.M28661
import P.M68071
import P.M31879
import P.M81169
import P.M30734
import P.M94947
import P.M70893
import P.M10674
import P.M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w578975

open w883580 w357961 w357961.w080701 w903466

namespace w044766

variable {w : w883580.w178017}

theorem w286981 {Γ : Type} (X : w131897 → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    w831599 X (K • z) = K • w831599 X z := by
  have hc := w140289 (X := w.A.M.F) X
  have hp := w304560 hc.1 hc.2 z
  refine w894829.w340780 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [w126598, w126598]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [w889675, w335579, show w831599 X z = v767560.proj {y | v050344 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem w729815 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : w889322 w (Γ × Φ)} (X : w131897 → Γ)
    (h : ∀ U : w131897 → Φ, w369767 (v908891 X U) → y.Y (v908891 X U) = y'.Y (v908891 X U)) :
    (v477383.push y).Y X = (v477383.push y').Y X := by
  show v477383.w085893 y X = v477383.w085893 y' X
  unfold v477383.w085893
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem w968733 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : w131897 → Γ}
    (hX : w369767 X) : ∃ U : w131897 → Φ, w369767 (v908891 X U) := by
  obtain ⟨U, hU, hi⟩ := w264918 Φ hX.1
  exact ⟨U, w250976.2 ⟨hX, hU, hi.symm⟩⟩

theorem w784814 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((v769418 n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [w349668 hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem w354826 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (v769418 n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [w349668 hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def v724479 {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : w889322 w (ZMod (2 ^ j))) :
    w889322 w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  v477383.w062687 ρ Prod.snd
    (v477383.v663963 _ (v477383.w546029 (Equiv.ofBijective _ (w823022 hnj))) (w889322.smul θ F))

theorem w721113 {sc : w816080} {j : ℕ} (hj : sc.n ≤ j) (F : w889322 w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : w131897 → ZMod (2 ^ j), w369767 B →
      dist (w831599 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • w851296 w.A.tow058570 fun o => (B o).val / 2 ^ sc.n))
        (w851296 w.A.tow058570 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    v477383.w623087 (v477383.push (v724479 hj θ (θ * (sc.T ^ 2).toNNReal) F)) (w889322.w780036 θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := w968733 (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : w369767 (v908891 A hex.choose) := hex.choose_spec
  have w489992 : (v477383.push (v724479 hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      w831599 A ((v724479 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (v908891 A hex.choose)) := by
    show v477383.w085893 _ A = _
    rw [v477383.w085893, dif_pos hex]
  have hB : w369767 fun o => v769418 sc.n j (A o, hex.choose o) :=
    v477383.w723595 (v477383.w546029 (Equiv.ofBijective _ (w823022 hj))) _ hU
  have w800715 : (fun o => ((v769418 sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => w784814 hj (A o, hex.choose o)
  have w539582 : w851296 w.A.tow058570 (fun o => (v769418 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      w851296 w.A.tow058570 hex.choose := by
    have e : (fun o => (v769418 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => w354826 hj (A o, hex.choose o)
    rw [e]
    exact w715882 (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [w800715, w539582] at h1
  have hY : (v724479 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (v908891 A hex.choose) =
      θ • (F.Y (fun o => v769418 sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • w851296 w.A.tow058570 hex.choose) := by
    rw [w658576, ← mul_smul]
    rfl
  rw [w489992, hY, w286981]
  show dist (θ • _) (θ • w851296 w.A.tow058570 A) ≤ _
  rw [w903466.w889043]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def v812463 {sc : w816080} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, w889322 w (ZMod (2 ^ k i))) :
    ∀ α : w536022 κ m, w889322 w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => v724479 (hk α.2) θ ρ (F α.2)

theorem w633448 {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end w044766

theorem w018503 {w : w883580.w178017} {sc : w816080} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.w514595 sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : w131897 → ZMod (2 ^ k i), w369767 B →
      dist (w831599 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • w851296 w.A.tow058570 fun o => (B o).val / 2 ^ sc.n))
        (w851296 w.A.tow058570 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    v477383.w623087
      (v477383.push (v477383.add
        (v477383.v663963 (w771594 (κ := κ) hk) (v477383.w546029 (w771594 (κ := κ) hk))
          (w889322.smul θ (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322)))
        (v477383.w062687 (θ * (sc.T ^ 2).toNNReal) Prod.snd v477383.v665726)))
      (w889322.w780036 θ) (θ * Real.sqrt (Fintype.card (w536022 κ m) * E)) := by
  have hN := v477383.w623087.v361912 (F := fun α => v477383.push (w044766.v812463 (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).tow223076.tow889322) α))
    (F' := fun _ : w536022 κ m => w889322.w780036 (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => w044766.w721113 (hk α.2) _ θ (htop α.2)
  rw [w044766.w633448] at hN
  intro X hX
  obtain ⟨w111153, w598021⟩ := (w834876 (E := fun α o => X o α)).1 hX
  have hR : (w889322.w780036 (w := w) θ).Y X =
      (w889322.v361912 fun _ : w536022 κ m => w889322.w780036 (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • w851296 w.A.tow058570 X = w381257 Finset.univ fun α => θ • w851296 w.A.tow058570 fun o => X o α
    rw [← w080701.w024786, w883580.w950493 w.A w598021 fun α => (w111153 α).1]
  rw [w044766.w729815 (y' := v477383.v663963 v477383.w750526 (v477383.w546029 v477383.w750526)
      (w889322.v361912 (w044766.v812463 (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).tow223076.tow889322))) X ?_,
    v477383.w373455 _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : w369767 fun o => v477383.w750526 (v908891 X U o) :=
    v477383.w723595 (v477383.w546029 v477383.w750526) _ hU
  have w079495 : w369767 U := (w250976.1 hU).2.1
  obtain ⟨-, w969483⟩ := (w834876 (E := fun α o => U o α)).1 w079495
  have hP := w450190.w774333
    (fun α : w536022 κ m => v477383.v663963 _ (v477383.w546029 (Equiv.ofBijective _ (w823022 (hk α.2))))
      (w889322.smul θ (J α.2).tow223076.tow889322))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV w969483
  refine Eq.trans ?_ hP.symm
  change (θ • w889322.w467756 _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • w851296 w.A.tow058570 _) = _
  rw [w305512]
  unfold w889322.w467756
  rw [w080701.w024786]
  rfl

end w920300.Filter.w578975
