module
public import P.M61046
import P.M56411
import P.M18713
import P.M88333
import P.M20154
import P.M42304
import P.M17602
import P.M19347

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876.w439725
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w365845

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace w415436

theorem w557952 : w369767 (fun ω α => w223371 (p := p) (m := m) ι r α ω) := by
  have h := w536483 (p := p) (m := m) (ι := ι) (1 : w234091 p m) (r + 1)
  simpa [w223371, w080701.v099498] using h

theorem w068519 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • w883580.Cone.w398937 n (w868153 U)) =
      w908345 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [w908345, w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem w383242 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    w228431 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem w763795 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) :
    w192414 n (fun i => k i • w883580.Cone.w398937 n (w868153 U)) := by
  rw [w068519 k n U]
  exact w925054.w786595 (w383242 _ _) hU hUI

theorem w522389 (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    w883580.Cone.v376252 p n (k • a) b = (k : ℝ) * w883580.Cone.v376252 p n a b := by
  unfold w883580.Cone.v376252
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold w025060
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w883580.v036057, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem w650936 (n : ℕ) (γ : ℝ → ℝ≥0) (a : w228079 r) :
    w183652 p n (w978905 r n γ) a = w183652 p n (v993865 r n γ) a + w362081 p n (v993865 r n γ) a := by
  unfold w362081 w183652
  rw [← Equiv.sum_comp Fin.revPerm (fun i => w883580.Cone.v376252 p n (v993865 r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, v993865, w978905, w522389]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end w415436

theorem w926123 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    (hfc : w518834 p (w908345 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y)
    (hfy : w518834 p (w908345 y U)) (hgy : w118923 p (w868153 U) (w908345 y U)) :
    ∃ w : W.M.F, w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) = (w225003 hφ (X := X) r).w807418 ⊞₂ w ∧
      (w225003 hφ (X := X) r).w746031 w ∧
      w183652 p (m + 1) (w908345 y U) (w908345 c U) + w530770 (w225003 hφ (X := X) r).up (w229661 (U := U) (m := m) S ι c) ≤
        w530770 w (w229661 (U := U) (m := m) S ι c) := by
  classical
  set Z : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => w223371 (p := p) (m := m) ι r α ω with w508491
  obtain ⟨hsplit, w028350⟩ := w418820.w202069 S ι hφ hU hUI ok hX hy hfy
  have hfr := w418820.w651236 S ι hU hUI hy hfy hgy
  rw [hfr] at hsplit w028350
  refine ⟨_, hsplit, w028350, ?_⟩
  have w512847 : w369767 Z := w415436.w557952 ι
  have w262958 : MeasurableSet U := hU.measurableSet
  have ha : w192414 (m + 1) (w908345 c U) := w925054.w786595 hc w262958 hUI
  have w083031 : w192414 (m + 1) (w908345 y U) := w925054.w786595 hy w262958 hUI
  have hUT : w192414 (m + 1) (v993865 r (m + 1) (w868153 U)) :=
    w415436.w763795 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) w262958 hUI
  have w778637 : w192414 (m + 1) (w978905 r (m + 1) (w868153 U)) :=
    w415436.w763795 (fun _ : Fin (r + 1) => r) (m + 1) w262958 hUI
  have hfU : w518834 p (v993865 r (m + 1) (w868153 U)) := by
    intro i j μ _
    simp only [v993865, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have w698479 := w645679.w188091 S ι hφ (r := r) hU hUI ok hX
  have hk := w483975 S ι hφ hU hUI ok hX hc
  have w444754 := (w698479.w584887 (w229661 (U := U) (m := m) S ι c)).1 hk.1
  have w674330 := w828581 (w229661 (U := U) (m := m) S ι c)
    (w085783 S (m + 1) (w908345 y U) Z 1 ⊞₂ w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) Z 0)
    (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up)
  have w399631 := w828581 (w229661 (U := U) (m := m) S ι c) (w085783 S (m + 1) (w908345 y U) Z 1)
    (w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) Z 0)
  have w817816 : w530770 (w085783 S (m + 1) (w908345 y U) Z 1) (w229661 (U := U) (m := m) S ι c) =
      w183652 p (m + 1) (w908345 y U) (w908345 c U) := by
    have h := w157749 S w083031 ha w512847 (some 1)
    simpa [w497057, w229661] using h
  have w639430 : w530770 (w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) Z 0) (w229661 (U := U) (m := m) S ι c) =
      w362081 p (m + 1) (v993865 r (m + 1) (w868153 U)) (w908345 c U) := by
    have h := w995349 S hUT ha hfU hfc w512847 (u := some 1) (v := some 0)
      (by simp [v617641.v500975])
    simpa [w497057, w229661] using h
  have w814983 : w530770 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) Z 0) (w229661 (U := U) (m := m) S ι c) =
      w183652 p (m + 1) (w978905 r (m + 1) (w868153 U)) (w908345 c U) := by
    have h0 := w974247 S w778637 (fun _ => rfl) w512847 (some 0)
    have h1 := w974247 S w778637 (fun _ => rfl) w512847 (some 1)
    have h := w157749 S w778637 ha w512847 (some 1)
    simp only [w497057] at h0 h1 h
    rw [h0, ← h1]
    simpa [w229661] using h
  have hgr := w415436.w650936 (p := p) (m + 1) (w868153 U) (w908345 c U)
  have w974735 := w956444 S ι hφ hU hUI ok hX hc hfc
  rw [w044525] at w817816 w639430 w814983
  rw [w974735, w044525]
  linarith

end w920300.w047857.w644876.w439725
