module
public import P.M87529
public import P.M29038
public import P.M79874
public import P.M01645
public import P.M29024
public import P.M17602
public import P.M28661
public import P.M62551
import P.M12329
import P.M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845.w755675
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w253145 (hUI : U ⊆ v383305 p) (μ : ℝ) : w868153 U μ ≤ (p : ℝ≥0) := by
  unfold w868153
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem w693505 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) : w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem w806833 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := by
  have h := w536483 (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω α => w223371 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [w223371]
    rw [w151609.w981806]
  rwa [e] at h

theorem w555384 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) :
    (w225003 hφ (X := X) r).up.v463997 = 0 ∧ (w225003 hφ (X := X) r).w807418.v463997 = 0 := by
  have hT : w192414 (m + 1) (v993865 r (m + 1) (w868153 U)) := by
    intro i
    have hb : w883580.w849085 (m + 1) (w883580.Cone.w398937 (m + 1) (w868153 U)) :=
      w883580.Cone.w447364 (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, w253145 hUI⟩ le_rfl
    show w883580.w849085 (m + 1) ((r - (i : ℕ)) • w883580.Cone.w398937 (m + 1) (w868153 U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact w693505 hb _
  have hd : (w225003 hφ (X := X) r).w807418.v463997 = 0 := by
    rw [(w136110 S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((w883580.Cone.w339247 S (fun i => hT (Fin.rev i))).w252960 _ (w806833 ι)).v463997
  refine ⟨?_, hd⟩
  have h := (w225003 hφ (X := X) r).w224517.w573892
  linarith

theorem w049334 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (hc : w228431 (m + 1) c) :
    (w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 ι r α ω) 1).v463997 = 0 := by
  have hT : w192414 (m + 1) (w908345 c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • w868153 U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (w253145 hUI μ)
    · show c i (k + 1) • w868153 U μ ≤ c i k • w868153 U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • w868153 U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((w883580.Cone.w339247 S hT).w252960 _ (w137077.w954222 (w806833 ι) _)).v463997

end w920300.w047857.w365845.w755675

end
