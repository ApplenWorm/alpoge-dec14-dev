module

public import P.M16723
public import P.M30832
public import P.M05655
import P.M65294
import P.M47387
import P.M77897

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace w357961.w560388.w956726
open w904492 w322504 w903466 w357961.w080701 w357961.w080701.w072085

section Limits
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w044019 {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, w919496.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => w919496.w427529 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (w919496.w668624 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (w560912.w178012 (x n) x₀ a hr)

theorem w385725 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (w381057 R z) z) atTop (𝓝 0) := by
  refine (w560912.w829514 z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine w560912.ext (funext fun a => ?_)
  rw [(w179018 R z).1 a, w408450, w560912.w664324, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem w751734 (G : w067741 M) :
    Tendsto (fun R : ℕ => w322504.v857391 (1 - G.v780494 (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.w912097.comp lim).congr fun R => ?_
  refine congrArg (fun e => w322504.v857391 (1 - e)) (G.w061948 fun i => ?_)
  rw [w511221, G.w936783]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem w914042 {u e : M.tov747052.w775052} {P B : M.Sub Unit} (h : ∀ v ∈ v602622 P, e.1 v = v → u.1 v ∈ v602622 B) :
    w919496.rel (P.v945542 u : M.Sub Unit) B ≤ w322504.v857391 (1 - e) := by
  have le : (P ⊓ v747052.Sub.w884235 (1 - e) ⊥).v945542 u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (v747052.Sub.v860310.1 hx.2) ()
    exact w319274 le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := w685047 u inf_le_left le
  rw [w629957, w193360 (1 - e) P] at this
  linarith [w168669 (w291878 (1 - e) P), w832570 (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

@[simp] theorem w307307 (a b c : M.F) : w741632 a b c ((0 : w702044 p) : OnePoint (w702044 p)) = a := by simp [w741632]
@[simp] theorem w436195 (a b c : M.F) : w741632 a b c ((1 : w702044 p) : OnePoint (w702044 p)) = b := by simp [w741632]
@[simp] theorem w044821 (a b c : M.F) : w741632 a b c OnePoint.infty = c := by simp [w741632]

theorem w355170 {v : OnePoint (w702044 p)} :
    v ∈ w592841 p ↔ v = (0 : w702044 p) ∨ v = (1 : w702044 p) ∨ v = OnePoint.infty := by simp [w592841]

theorem w267378 (f : OnePoint (w702044 p) → ℝ) :
    ∑ v ∈ w592841 p, f v = f (0 : w702044 p) + f (1 : w702044 p) + f OnePoint.infty := by
  classical
  rw [w592841, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem w096079 (T : w527648 M) (t : w702044 p) :
    w926984 p (w592841 p) (w741632 T.x₀ T.x₁ T.x') t = T.v319415.v565840.v892529 (t, 1) := by
  refine w986345 p _ _ _ T.v319415 ![(0 : w702044 p), OnePoint.infty, (1 : w702044 p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [w355170]
    tauto
  · fin_cases v <;> simp [v999155.v957874, w527648.v319415, w527648.v259673, v749107]
  · fin_cases v <;> simp [w527648.v319415]

theorem w725376 (a b c a' b' c' : M.F) (s : OnePoint (w702044 p)) :
    dist (w926984 p (w592841 p) (w741632 a b c) s) (w926984 p (w592841 p) (w741632 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [w267378] using w228926 p (w592841 p) (w741632 a b c) (w741632 a' b' c') s

theorem w371053 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (w702044 p)) (r : ℝ) :
    (w926984 p (w592841 p) (w741632 a b c) s).step r ≤ (w926984 p (w592841 p) (w741632 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (w702044 p) → ℝ := fun v => if v = (0 : w702044 p) then α else if v = (1 : w702044 p) then β else γ
  have sum : ∑ v ∈ w592841 p, k v = α + β + γ := by simp [w267378, k]
  rw [← w560912.w328518, ← sum, ← w318305]
  refine w246262 p _ _ _ s (fun v w573381 => ?_) r
  rcases w355170.1 w573381 with rfl | rfl | rfl <;> simpa [k]

theorem w348066 (a b c : M.F) (e : ℕ) (t : w702044 p) :
    w926984 p (w592841 p) (w741632 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • w926984 p (w592841 p) (w741632 a b c) (t ^ p ^ e : w702044 p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (v343061 p) = w592841 p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, w291200, w723175, w221422, w592841]
  have h := w878228 p (w741632 a b c) ((w143928.v254319 (w702044 p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [v485831, w143928.w447324, nodes, w194274.w149437] at h
  rw [← h]
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  rcases w355170.1 w573381 with rfl | rfl | rfl <;> simp

variable (G : w067741 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem w272776 (t : w702044 p) :
    Tendsto (fun R => (w501155 G b R).v319415.v565840.v892529 (t, 1)) atTop (𝓝 (w926984 p (w592841 p) (w741632 (v836415 G) b (w517423 G)) t)) := by
  have lim := ((w385725 (z := v836415 G) fun a => by rw [w693275, w693275, Int.ceil_intCast]).add
    (w385725 int)).add (w385725 (z := w517423 G) fun a => by rw [w450662, w450662, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← w096079]
  exact w725376 ..

theorem w898538 (low : ∀ n, w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 (w702044 p) (-1) (-1) n))) {t : w702044 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.tov747052.w775052ˣ} (hu : u.1 = G.v688623 fun H => t⁻¹ ^ H) :
    w926984 p (w592841 p) (w741632 (v836415 G) b (w517423 G)) t = w610807 u b := by
  have w265827 : ∀ l : ℤ, (b.step l).v945542 u.1 ≤ (w926984 p (w592841 p) (w741632 (v836415 G) b (w517423 G)) t).step l := fun l => by
    refine w044019 (w272776 G int t) (w751734 G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact w914042 fun v hb w573381 => hu ▸ w122942 G low w573381 hR hb h₀ h₁
  refine (w560912.w112386 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [w440119, int]
    exact (w265827 _).trans (w560912.anti _ (Int.le_ceil a))
  · rw [w931324, w267378, w307307, w436195, w044821, add_right_comm, w931742, zero_add]
    rw [w610807, w322504.w842033, w560912.w274516]

end w357961.w560388.w956726
