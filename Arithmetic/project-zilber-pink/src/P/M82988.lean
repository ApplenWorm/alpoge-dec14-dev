module

public import P.M89851
public import P.M80661

namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (F H w553964 φ)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w036615 w851296 w148287 w123835 v050344 Indep)
export _root_.w357961.w080701 (w131897 w328301 w369767 w822078 w497732 w834850)
export _root_.w357961.w080701 (w771558 w761758 w406516 w228926 v343061 w205776)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w043260 w224517)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime]

abbrev w630197 (p : ℕ) [Fact p.Prime] := w058570 (AlgebraicClosure (ZMod p))

namespace w191077

variable {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem w631275 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (v812354 p N z s) (v812354 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (w228926 p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (v343061 p).injective _]

theorem w996528 (h : ∀ v ∈ N, z v = z' v) (s) : v812354 p N z s = v812354 p N z' s := by
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
  simp only [Function.leftInverse_invFun (v343061 p).injective w, h w hw]

theorem w438006 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v))
    (c : ℝ≥0) (s) :
    v812354 p N (fun v => z v ⊞₂ c • n) s = v812354 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (v343061 (K := w702044 p) p),
      w560912.w746031 n n' (z (Function.invFun (v343061 (K := w702044 p) p) v)) := by
    rintro _ w573381; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    simpa [Function.leftInverse_invFun (v343061 p).injective w] using hk w hw
  unfold v812354
  rw [w406516 p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end w191077

open w191077

variable {W : w630197 p}

theorem w862898 (g : w328301) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • v812354 p N z s = v812354 p N (fun v => g • z v) s :=
  (w761758 _ _ _ _ (W.act.hom g) (W.w610832 g Unit)).symm

theorem w747817 (S : Set w328301) : w148287 {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(w822078 S).1, (w822078 S).2, fun N z s hz g hg => by
    rw [w862898]; exact w191077.w996528 N (fun v w573381 => hz v w573381 g hg) s⟩

theorem w296129 {Γ : Type} (Z : w131897 → Γ) : w148287 {y : W.M.F | v050344 Z y} :=
  w747817 {g | w205776 g Z = Z}

theorem w786064 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, v050344 Z (y v)) (c : ℝ≥0) (s) :
    v812354 p N (fun v => y v ⊞₂ c • w851296 W T) s = v812354 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • w851296 W T := by
  obtain ⟨B, hB, hoff⟩ := hT.w503276 h
  rw [← hB.top (W := W)]
  exact w191077.w438006 N (w036615.w224517 B) (fun v w573381 => w036615.w043260 ((hy v w573381).v187697 hoff)) c s

theorem w191077.w445385 (g : ℕ → w328301) :
    w123835 {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, w834850] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((w903466.v984805.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [w497732]; exact w903466.w933315 _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v w573381 => tendsto_iff_dist_tendsto_zero.1 (h v w573381))
    rw [w862898]; exact w191077.w631275 N _ _ s

namespace w052702
open _root_.w357961.w080701.w052702

variable (B : w052702 p W.M) (g : w328301)

theorem w448787 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    w322504.w553964 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = w322504.w553964 S :=
  (W.w610832 g ι _).trans (B.w553964 ι S)

def move : w052702 p W.M := { B with φ := (W.act.hom g).comp B.φ, w553964 := B.w448787 g }

theorem w838187 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold w052702.F; split_ifs; exacts [rfl, (w834850 g).symm]

theorem w289700 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold w052702.H; split_ifs; exacts [rfl, (w834850 g).symm]

end w052702

end w357961.w534253.w357961.w080701
