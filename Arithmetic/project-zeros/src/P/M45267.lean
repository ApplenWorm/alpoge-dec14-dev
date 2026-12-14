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

theorem w044019 {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, w919496.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => w919496.w427529 ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := w560912.w178012 (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [w919496.w668624 A ((x n).step a) (x₀.step c)]

theorem w385725 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (w381057 R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : w381057 R z = z.v311397 R := w560912.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [w381057, w560912.w722726, w560912.w664324, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using w560912.w829514 z

theorem w751734 (G : w067741 M) :
    Tendsto (fun R : ℕ => w322504.v857391 (1 - G.v780494 (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.v780494 (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.w061948 fun l => by simp only [G.w936783, w511221, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.w912097.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem w914042 {u e : M.tov747052.w775052} {P B : M.Sub Unit}
    (h : ∀ v ∈ v602622 P, e.1 v = v → u.1 v ∈ v602622 B) :
    w919496.rel (P.v945542 u : M.Sub Unit) B ≤ w322504.v857391 (1 - e) := by
  have h₁ := w685047 u (inf_le_left (b := v747052.Sub.w884235 (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (w690527.2 (h _ (w690527.1 hxP) h0.symm))
  have h₃ : w553964 (P.v945542 (1 - e) : M.Sub Unit) ≤ w322504.v857391 (1 - e) :=
    w168669 (v747052.Sub.w316784 _ le_top)
  linarith [w193360 (1 - e) P, w629957 (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

@[simp] theorem w307307 (a b c : M.F) : w741632 a b c ((0 : w702044 p) : OnePoint (w702044 p)) = a := by
  simp [w741632]
@[simp] theorem w436195 (a b c : M.F) : w741632 a b c ((1 : w702044 p) : OnePoint (w702044 p)) = b := by
  simp [w741632]
@[simp] theorem w044821 (a b c : M.F) : w741632 a b c OnePoint.infty = c := by
  simp [w741632]

theorem w355170 {v : OnePoint (w702044 p)} :
    v ∈ w592841 p ↔ v = (0 : w702044 p) ∨ v = (1 : w702044 p) ∨ v = OnePoint.infty := by
  simp [w592841]

theorem w267378 (f : OnePoint (w702044 p) → ℝ) :
    ∑ v ∈ w592841 p, f v = f (0 : w702044 p) + f (1 : w702044 p) + f OnePoint.infty := by
  simp [w592841, add_assoc]

theorem w096079 (T : w527648 M) (t : w702044 p) :
    w926984 p (w592841 p) (w741632 T.x₀ T.x₁ T.x') t = T.v319415.v565840.v892529 (t, 1) := by
  refine w986345 p _ _ _ T.v319415 ![(0 : w702044 p), OnePoint.infty, (1 : w702044 p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [w355170, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [v999155.v957874, w527648.v319415, w527648.v259673, v749107]
  · fin_cases v <;> simp [w527648.v319415]

theorem w725376 (a b c a' b' c' : M.F) (s : OnePoint (w702044 p)) :
    dist (w926984 p (w592841 p) (w741632 a b c) s) (w926984 p (w592841 p) (w741632 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (w228926 p _ _ _ s).trans_eq (by simp [w267378])

theorem w371053 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (w702044 p)) (r : ℝ) :
    (w926984 p (w592841 p) (w741632 a b c) s).step r ≤
      (w926984 p (w592841 p) (w741632 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (w702044 p) → ℝ := fun v =>
    if v = (0 : w702044 p) then α else if v = (1 : w702044 p) then β else γ
  rw [show α + β + γ = ∑ v ∈ w592841 p, w v by simp [w267378, w], ← w560912.w328518,
    ← w318305]
  refine w246262 _ _ _ _ _ (fun v w573381 a => ?_) r
  rcases w355170.1 w573381 with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem w348066 (a b c : M.F) (e : ℕ) (t : w702044 p) :
    w926984 p (w592841 p) (w741632 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • w926984 p (w592841 p) (w741632 a b c) (t ^ p ^ e : w702044 p) := by
  classical
  refine (w771558 _ _ _ (fun v => (p : ℝ≥0) ^ e • w741632 a b c v) _ fun v _ => ?_).trans ?_
  · unfold w741632; split_ifs <;> rfl
  rw [show w592841 p = Finset.map (v343061 p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [w355170, v343061], ← w194274.w149437 p e t, ← w878228]
  exact congrArg (w926984 p _ _) (w143928.w447324 _ e _).symm

variable (G : w067741 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem w272776 (t : w702044 p) :
    Tendsto (fun R => (w501155 G b R).v319415.v565840.v892529 (t, 1)) atTop
      (𝓝 (w926984 p (w592841 p) (w741632 (v836415 G) b (w517423 G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((w385725 (z := v836415 G) fun a => by simp [w693275]).add
      (w385725 int)).add
      (w385725 (z := w517423 G) fun a => by simp [w450662]))
  rw [← w096079]
  exact w725376 ..

theorem w898538
    (low : ∀ n, w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 (w702044 p) (-1) (-1) n))) {t : w702044 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.tov747052.w775052ˣ} (hu : u.1 = G.v688623 fun H => t⁻¹ ^ H) :
    w926984 p (w592841 p) (w741632 (v836415 G) b (w517423 G)) t = w610807 u b := by
  refine (w560912.w112386 (fun a => ?_) ?_).symm
  · rw [w440119, int a]
    refine (w044019 (w272776 G int t) (w751734 G) ?_).trans
      ((w926984 ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine w914042 fun v w573381 hpr => ?_
    rw [hu]
    exact w122942 G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) w573381 h₀ h₁
  · simp only [w931324, w267378, w307307, w436195, w044821]
    unfold w610807 w322504.w842033
    rw [w560912.w274516]
    linarith [w931742 G]

end w357961.w560388.w956726
