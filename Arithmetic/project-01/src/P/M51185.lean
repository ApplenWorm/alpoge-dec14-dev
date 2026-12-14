module

public import P.M68397
public import P.M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime]

abbrev w630197 (p : ℕ) [Fact p.Prime] := w058570 (AlgebraicClosure (ZMod p))

namespace w191077
variable {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem w737623 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v

theorem w631275 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (v812354 p N z s) (v812354 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [v812354, Finset.sum_map, w737623] using w228926 p (N.map (v343061 p))
    (fun v => z (Function.invFun (v343061 p) v)) (fun v => z' (Function.invFun (v343061 p) v)) (v343061 p s)

theorem w996528 (h : ∀ v ∈ N, z v = z' v) (s) : v812354 p N z s = v812354 p N z' s :=
  dist_le_zero.1 ((w631275 N z z' s).trans_eq (Finset.sum_eq_zero fun v w573381 => by rw [h v w573381, dist_self]))

theorem w438006 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (c : ℝ≥0) (s) :
    v812354 p N (fun v => z v ⊞₂ c • n) s = v812354 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have w990904 : ∀ v ∈ N.map (v343061 (K := w702044 p) p), w560912.w746031 n n' (z (Function.invFun (v343061 p) v)) := fun v w573381 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
    rw [w737623]
    exact hk u hu
  simpa only [v812354, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    w406516 p _ _ (v343061 p s) hn w990904 fun _ => c
end w191077
open w191077

variable {W : w630197 p}
theorem w862898 (g : w328301) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • v812354 p N z s = v812354 p N (fun v => g • z v) s :=
  (w761758 p _ _ _ (W.act.hom g) (W.w610832 g Unit)).symm
theorem w747817 (S : Set w328301) : w148287 {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(w822078 S).1, (w822078 S).2, fun N z s hz g hg => by
    rw [w862898]
    exact w996528 N (fun v w573381 => hz v w573381 g hg) s⟩
theorem w296129 {Γ : Type} (Z : w131897 → Γ) : w148287 {y : W.M.F | v050344 Z y} := w747817 {g | w205776 g Z = Z}
theorem w786064 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, v050344 Z (y v)) (c : ℝ≥0) (s) :
    v812354 p N (fun v => y v ⊞₂ c • w851296 W T) s = v812354 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • w851296 W T := by
  obtain ⟨B, hB, w512847⟩ := hT.w503276 h
  rw [← hB.top]
  exact w438006 N B.w224517 (fun v w573381 => w036615.w043260 ((hy v w573381).v187697 w512847)) c s

theorem w191077.w445385 (g : ℕ → w328301) :
    w123835 {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, w834850] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (w903466.v984805.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, w497732, Function.comp_def] using
      (w327532.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, w305471⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v w573381 => tendsto_iff_dist_tendsto_zero.1 (h v w573381)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [w862898]
    exact w631275 N _ _ s

namespace w052702
variable (B : w052702 p W.M) (g : w328301)
theorem w448787 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    w322504.w553964 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = w322504.w553964 S := (W.w610832 g ι _).trans (B.w553964 ι S)
def move : w052702 p W.M := { B with φ := (W.act.hom g).comp B.φ, w553964 := B.w448787 g }
theorem w838187 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (w834850 g).symm]
theorem w289700 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (w834850 g).symm]
end w052702

end w357961.w080701
