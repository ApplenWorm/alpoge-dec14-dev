module
public import P.M98678
public import P.M23016

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w510689
open w903466 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (s : OnePoint K)

omit [Infinite K] in
private theorem w486637 {M' : w322504.{0} K} (π : v785806 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (t : ℝ≥0) (a : ℝ) :
    π.app Unit ((t • x).step a) ≤ (t • y).step a := by
  rw [w560912.v050755, w560912.v050755, w560912.w994537, w560912.w994537]
  split_ifs <;> simp [w560912.w683294, h]
  split_ifs <;> simp [π.w696044]

omit [Infinite K] in
theorem w226867 {M' : w322504.{0} K} (π : v785806 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((w381057 R x).step a) ≤ (w381057 R y).step a := by
  simp only [w381057, w560912.w722726, w560912.w664324]
  split_ifs <;> simp [h, π.w696044]

theorem w609471 {M' : w322504.{0} K} (π : v785806 M M') (Λ : w143928 K) (z' : OnePoint K → w559729 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((w397415 Λ N z s f).step a) ≤ (w397415 Λ N z' s f).step a := by
  refine w486637 π (fun b => π.w907076 _ _ rfl (fun v c => ?_) (w420380 _) b) _ a
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.v485831 f)).equivFin.symm v).2
  refine w226867 π (w486637 π (hz _ ?_) _) _ c
  rwa [← hwv, w143928.w463702]

theorem lax {M' : w322504.{0} K} (π : v785806 M M') (z' : OnePoint K → w559729 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((w926984 p N z s).step a) ≤ (w926984 p N z' s).step a :=
  w560912.w733645 (π.app Unit).monotone (fun _ _ h => π.w994276 h) (w272921 p N z s)
    (w272921 p N z' s) (fun f b => w609471 N z s π _ z' hz f b) a

theorem w098208 (V : w559729 M) : ∑ v ∈ N, w530770 V (z v) ≤ w530770 V (w926984 p N z s) := by
  have h := w269580 p N z s V
  rwa [w044525 (w926984 p N z s), Finset.sum_congr rfl fun v _ => w044525 (z v) V] at h

theorem w623842 (A : v885827 M) (hA : w530770 (w560912.v777704 A) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 A) (z v)) :
    w926984 p N (fun v => w346158 A ⊥ bot_le (z v)) s = w346158 A ⊥ bot_le (w926984 p N z s) := by
  refine w560912.w192795 (fun a => ?_)
    (by simpa only [w931324, w623694, w560912.w390320, w468558, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := w243837 A
  have e : ∀ T, v163401 A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := w318696 A ⊥ bot_le Unit T; rw [hπ Unit, w778425, w666671]
  rw [w373331, ← e ((w926984 p N _ s).step a)]
  exact (v163401 A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [w373331, hπ Unit]; exact inf_le_left) a)

theorem w879115 {M' : w322504.{0} K} {J : Type} (A : J → v885827 M) (ρ : ∀ j, v785806 (v728589 (A j) ⊥ bot_le) M')
    (w779923 : v885827 M → v885827 M') (hgr : ∀ S H, w779923 S ≤ H ↔ ∀ j, (ρ j).app Unit (v163401 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, w530770 (w560912.v777704 (A j)) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 (A j)) (z v))
    (z' : OnePoint K → w559729 M') (hz : ∀ v a, (z' v).step a = w779923 ((z v).step a)) (a : ℝ) :
    w779923 ((w926984 p N z s).step a) ≤ (w926984 p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← w373331, ← w623842 p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => by rw [hz, w373331]; exact (hgr _ _).1 le_rfl j) a

theorem w659963 {R : ℝ} (hz : ∀ v ∈ N, (z v).v804745 R) : (w926984 p N z s).v804745 (N.card * R) := by
  have hc : ∀ c : ℝ, w926984 p N (fun _ => (w560912.const c : w559729 M)) s = w560912.const (N.card * c) := fun c => by
    simpa only [w560912.w787464, w686456, Finset.sum_const, nsmul_eq_mul]
      using w318305 p N (fun _ => (0 : w559729 M)) s fun _ => c
  refine w560912.w075250.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using w246262 p N _ z s (fun v w573381 => (w560912.w075250.1 (hz v w573381)).1) a
  · simpa only [hc] using w246262 p N z _ s (fun v w573381 => (w560912.w075250.1 (hz v w573381)).2) a

theorem w171602 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).v804745 R) (O : v885827 M) :
    dist (w346158 ⊤ O le_top (w926984 p N z s)) (w926984 p N (fun v => w346158 ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, w225675 (z v)) * √(w322504.w553964 O) := by
  obtain ⟨π, hπ⟩ := w335309 O
  have hd := w560912.w551802 (w429877 ⊤ O le_top (w659963 p N z s hz))
    (w659963 p N _ s fun v w573381 => w429877 ⊤ O le_top (hz v w573381)) fun a => by
      rw [w373331, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by rw [hπ Unit, w373331]) a
  simp only [w931324, w623694, w560912.w259590, Finset.sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, w530770 (w560912.v777704 O) (z v) ≤ w225675 (w560912.v777704 O) * ∑ v ∈ N, w225675 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (w248048 _ _)
  have hD : ∑ v ∈ N, (z v).v463997 - ∑ v ∈ N, w530770 (w560912.v777704 O) (z v) - (∑ v ∈ N, (z v).v463997 -
      w530770 (w560912.v777704 O) (w926984 p N z s)) ≤ (2 * ∑ v ∈ N, w225675 (z v)) * w225675 (w560912.v777704 O) := by
    linarith [(le_abs_self _).trans (w248048 (w560912.v777704 O) (w926984 p N z s)),
      mul_le_mul_of_nonneg_left (w575052 p N z s) (w603083 (w560912.v777704 O))]
  have hO : w225675 (w560912.v777704 O) = √(w322504.w553964 O) := by
    rw [← Real.sqrt_sq (w603083 (w560912.v777704 O)), w560912.w626534]; rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD
    (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR))).trans_eq (by ring))

omit [Infinite K] in
theorem w866923 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).v311397 A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => w560912.w829514 (z v)).eventually
    (gt_mem_nhds (by rwa [Finset.sum_const_zero]))).exists
  exact ⟨n, hn⟩

end w357961.w080701.w510689
