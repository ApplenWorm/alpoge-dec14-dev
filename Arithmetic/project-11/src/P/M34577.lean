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
theorem w226867 {M' : w322504.{0} K} (π : v785806 M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((w381057 R x).step a) ≤ (w381057 R y).step a := by
  simp only [w381057, w560912.w722726, w560912.w664324]
  split_ifs
  exacts [le_top, h _, (π.w696044 Unit).le]

theorem w609471 {M' : w322504.{0} K} (π : v785806 M M') (Λ : w143928 K) (z' : OnePoint K → w559729 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((w397415 Λ N z s f).step a) ≤ (w397415 Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.w955518 f).ne'
  rw [w397415, w397415, w560912.w927538 (inv_ne_zero hQ), w560912.w927538 (inv_ne_zero hQ)]
  refine π.w907076 (w215214 Λ N z f) (w215214 Λ N z' f) rfl (fun v b => ?_) (w420380 _) _
  refine w226867 π (fun c => ?_) _ b
  rw [w560912.w927538 hQ, w560912.w927538 hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, w143928.w463702]

theorem lax {M' : w322504.{0} K} (π : v785806 M M') (z' : OnePoint K → w559729 M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((w926984 p N z s).step a) ≤ (w926984 p N z' s).step a :=
  w560912.w733645 (π.app Unit).mono (fun _ _ h => π.w994276 h) (w272921 p N z s) (w272921 p N z' s)
    (w609471 N z s π _ z' hz) a

theorem w098208 (V : w559729 M) : ∑ v ∈ N, w530770 V (z v) ≤ w530770 V (w926984 p N z s) := by
  simpa only [w044525 V] using w269580 p N z s V

theorem w623842 (A : v885827 M) (hA : w530770 (w560912.v777704 A) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 A) (z v)) :
    w926984 p N (fun v => w346158 A ⊥ bot_le (z v)) s = w346158 A ⊥ bot_le (w926984 p N z s) := by
  obtain ⟨π, hπ⟩ := w243837 A
  refine w560912.w112386 (fun a => ?_) ?_
  · have := lax p N (fun v => w346158 A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [w373331, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := w318696 A ⊥ bot_le Unit ((w926984 p N (fun v => w346158 A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, w778425] at this
    rw [← hT, ← w666671]
    exact (v163401 A ⊥ bot_le Unit).mono this
  · simpa only [w931324, w623694, w560912.w390320, w468558, sub_zero] using hA

theorem w879115 {M' : w322504.{0} K} {J : Type} (A : J → v885827 M) (ρ : ∀ j, v785806 (v728589 (A j) ⊥ bot_le) M')
    (w779923 : v885827 M → v885827 M') (hgr : ∀ S H, w779923 S ≤ H ↔ ∀ j, (ρ j).app Unit (v163401 (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, w530770 (w560912.v777704 (A j)) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 (A j)) (z v))
    (z' : OnePoint K → w559729 M') (hz : ∀ v a, (z' v).step a = w779923 ((z v).step a)) (a : ℝ) :
    w779923 ((w926984 p N z s).step a) ≤ (w926984 p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← w373331, ← w623842 p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem w659963 {R : ℝ} (hz : ∀ v ∈ N, (z v).v804745 R) : (w926984 p N z s).v804745 (N.card * R) := by
  have const : ∀ c : ℝ, w926984 p N (fun _ => (w560912.const c : w559729 M)) s = w560912.const (N.card * c) := fun c => by
    have := w318305 p N (fun _ => (0 : w559729 M)) s fun _ => c
    simpa only [w686456, w560912.w787464, Finset.sum_const, nsmul_eq_mul] using this
  refine w560912.w075250.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact w246262 p N _ _ s (fun v w573381 => (w560912.w075250.1 (hz v w573381)).1) a
  · rw [← const]
    exact w246262 p N _ _ s (fun v w573381 => (w560912.w075250.1 (hz v w573381)).2) a

theorem w171602 {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).v804745 R) (O : v885827 M) :
    dist (w346158 ⊤ O le_top (w926984 p N z s)) (w926984 p N (fun v => w346158 ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, w225675 (z v)) * √(w322504.w553964 O) := by
  obtain ⟨π, hπ⟩ := w335309 O
  have le := lax p N z s π (fun v => w346158 ⊤ O le_top (z v)) fun v _ a => by rw [hπ, w373331]
  rw [hπ] at le
  refine (w560912.w551802 (w429877 _ _ _ (w659963 p N z s hz))
    (w659963 p N _ s fun v w573381 => w429877 _ _ _ (hz v w573381)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have w846961 : w225675 (w560912.v777704 O) = √(w322504.w553964 O) := by
    rw [← w322504.w230914, ← w560912.w626534, Real.sqrt_sq (w603083 _)]
  have h₁ : w530770 (w560912.v777704 O) (w926984 p N z s) ≤ √(w322504.w553964 O) * ∑ v ∈ N, w225675 (z v) :=
    (le_abs_self _).trans ((w248048 _ _).trans
      (w846961 ▸ mul_le_mul_of_nonneg_left (w575052 p N z s) (w603083 _)))
  have h₂ : -∑ v ∈ N, w530770 (w560912.v777704 O) (z v) ≤ √(w322504.w553964 O) * ∑ v ∈ N, w225675 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (w846961 ▸ w248048 _ _)
  simp only [w931324, w623694, w560912.w226703, w560912.w120078, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem w866923 {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).v311397 A) < ε := by
  have := tendsto_finsetSum N fun v _ => w560912.w829514 (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end w357961.w080701.w510689
