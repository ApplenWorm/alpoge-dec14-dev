module
public import P.M69044
public import P.M81457
public import P.M72247
import P.M57842
import all P.M81284

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.v819237
open w903466 v767560 w080701 w188164
variable {p : ℕ} [Fact p.Prime]

section w897473
variable {M : w322504.{0} (w702044 p)} {N : Finset (OnePoint (w702044 p))} {z z' : OnePoint (w702044 p) → M.F}

theorem w404822 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, w903466.w478944 n n' (z v)) (s) :
    w903466.w478944 n n' (w926984 p N z s) :=
  (w560912.w880964.w584887 hn _).1 (w275538 p N z s hn fun v w573381 => (w560912.w880964.w584887 hn _).2 (hk v w573381))

theorem w496992 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, w903466.w478944 n n' (z v))
    (a : OnePoint (w702044 p) → ℝ≥0) (s) :
    w926984 p N (fun v => z v ⊞₂ a v • n) s = w926984 p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  w406516 p N z s hn (fun v w573381 => (w560912.w880964.w584887 hn _).2 (hk v w573381)) a

theorem w087218 {P : Set M.F} (hP : w848504 P) {x : OnePoint (w702044 p) → M.F}
    {φ : OnePoint (w702044 p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, w302273 P (x v) (φ v)) {y : M.F}
    (hy : w302273 P y fun u => ∑ v ∈ N, φ v u) (s) : w926984 p N (fun v => z v ⊞₂ x v) s = w926984 p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, w302273 P y (fun u => ∑ v ∈ D, φ v u) ∧
      w926984 p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = w926984 p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, w302273.v665726 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', w224517, par⟩ := (hx a).w535709
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v w573381 => by
        split_ifs
        exacts [hP.box _ (hz v w573381) _ (hx v).mem, hz v w573381]
      have one := w496992 w224517 (fun v w573381 => par _ (mem v w573381)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← w903466.w478944.v084743 w224517 (w404822 w224517 (fun v w573381 => par _ (hz v w573381)) s) (par y hy.mem), ← e, ← one]
      refine w771558 p _ _ _ _ fun v _ => ?_
      by_cases w573381 : v = a
      · simp [w573381, ha]
      · simp [w573381]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.v633342 hy' fun _ _ => rfl, ← e]
  exact w771558 p _ _ _ _ fun v w573381 => (ite_eq_left w573381).symm

theorem w596084 (h : ∀ s ∉ N, w926984 p N z s = w926984 p N z' s) : v090231 p N z = v090231 p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, w225675 (w926984 p N z s) = r) → w530770 (v090231 p N z) (v090231 p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((v090231 p N z).w784594 (v090231 p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [w865830, ← h s hs, w206583, hr s hs]))
  have left := prod _ fun s _ => (w722065 p N z s).symm
  have right := prod _ fun s hs => (congrArg w225675 (h s hs)).trans (w722065 p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [v758105]
  linarith

theorem w106677 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (w702044 p) → M.F) (s) :
    w926984 p (C.map (v343061 p)) z (v343061 p s) = v812354 p C (fun v => z (v343061 p v)) s :=
  w771558 p _ _ _ _ fun v w573381 => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 w573381
    rw [Function.leftInverse_invFun (v343061 p).injective]
end w897473

variable {W : w630197 p} {j : ℕ}

theorem w901481 (σ : w328301) (N) (z : OnePoint (w702044 p) → W.M.F) (s) :
    σ • w926984 p N z s = w926984 p N (fun v => σ • z v) s :=
  (w761758 p _ _ _ (W.act.hom σ) (W.w610832 σ Unit)).symm

variable [W.IsDense] {g : w234091 p j} {β : OnePoint (w702044 p) → ℕ →₀ ℝ} {z : OnePoint (w702044 p) → W.M.F}

theorem w516010 {d : ℕ} {N : Finset (OnePoint (w702044 p))} (hz : ∀ v ∈ N, v086637 d g (β v) (z v)) (s) :
    v086637 d g (∑ v ∈ N, β v) (w926984 p N z s) := by
  obtain ⟨I, on, hI⟩ := w314045 fun v w573381 => (hz v w573381).1
  refine w930299.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    w404822 (w616543 _) (fun v w573381 => (w930299.1 (hz v w573381)).2.1) s, fun σ hσ => ?_⟩
  · rw [w901481]
    exact w771558 p _ _ _ _ fun v w573381 => on v w573381 a I' ha hd
  · rw [← w087218 w367691 (fun v w573381 => w026069 (on v w573381) hI g) (fun v => w588119 w431635 g (β v))
      (w408716 w431635 g N β), w901481]
    exact w771558 p _ _ _ _ fun v w573381 => (w930299.1 (hz v w573381)).2.2 σ hσ

variable {D : v873289 W} {η l : ℝ} (h : w080701.w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
include h hG

theorem w312847 {N : Finset (OnePoint (w702044 p))} (hz : ∀ v ∈ N, w160238 G g (β v) (z v)) (s) :
    w160238 G g (∑ v ∈ N, β v) (w926984 p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, w414638 g (∑ v ∈ N, β v)] with d a b
  have prec := w516010 (fun v w573381 => (a v w573381).1) s
  refine ⟨prec, le_antisymm (w189828 h hG b.1 b.2 prec) ?_⟩
  rw [w447445 h hG b.1, ← Finset.sum_congr rfl fun v w573381 => (a v w573381).2, w044525]
  simpa only [w044525 (w071100 G d)] using w269580 p N z s (w071100 G d)

theorem w911455 (O : w787681 D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (v343061 p), w160238 G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.w779923 (w926984 p (C.map (v343061 p)) z (v343061 p s)) = w926984 p (C.map (v343061 p)) (fun v => O.w779923 (z v)) (v343061 p s) := by
  rw [w106677, w106677]
  exact w687943 h hG O.T C (fun v w573381 => hz _ (Finset.mem_map_of_mem _ w573381)) s

theorem w788233 (O : w787681 D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (v343061 p), w160238 G g (β v) (z v)) {s} (hs : s ∉ C.map (v343061 p)) :
    O.w779923 (w926984 p (C.map (v343061 p)) z s) = w926984 p (C.map (v343061 p)) (fun v => O.w779923 (z v)) s := by
  refine w220537 p _ z O.T.w779923 (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [w862496 p _ _ s (v343061 p OnePoint.infty), w862496 p _ z s (v343061 p OnePoint.infty),
    ← w911455 h hG O hz, O.w864227]

end w357961.w560388.v819237
