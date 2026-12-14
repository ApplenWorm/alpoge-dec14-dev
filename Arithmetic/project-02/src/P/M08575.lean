module

public import P.M68397

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w159237
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

section w334822
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem w570511 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v
theorem w996528 (h : ∀ v ∈ C, z v = z' v) : v812354 p C z s = v812354 p C z' s :=
  w771558 p _ _ _ _ fun v w573381 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    rw [w570511, h w hw]
theorem w928192 : dist (v812354 p C z s) (v812354 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (w228926 p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, w570511]
theorem w516692 (u : M.F) : ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  refine (w269580 p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, w570511]
private theorem w421938 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) :
    ∀ v ∈ C.map (v343061 p), w560912.w746031 n n' (z (Function.invFun (v343061 (K := w702044 p) p) v)) := fun v w573381 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
  rw [w570511]
  exact (w560912.w880964.w584887 hn _).2 (hk w hw)
theorem w941638 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) :
    w903466.w478944 n n' (v812354 p C z s) :=
  (w560912.w880964.w584887 hn _).1 (w275538 p _ _ _ hn (w421938 C hn hk))
theorem w201735 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) (c : ℝ≥0) :
    v812354 p C (fun v => z v ⊞₂ c • n) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (w406516 p _ _ _ hn (w421938 C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end w334822

structure v033979 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  w485235 : n₀ ⊞₂ n₀' = 0
  w542027 : n₁ ⊞₂ n₁' = 0
  keep : w903466.w478944 n₀ n₀' n₁
def w632332 (n₀ n₀' n₁ n₁' x : M.F) : Prop := w903466.w478944 n₀ n₀' x ∧ w903466.w478944 n₁ n₁' x

namespace v033979
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : v033979 n₀ n₀' n₁ n₁')
include T
theorem w365343 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) : w632332 n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.w485235 hx.1 hy.1, .box T.w542027 hx.2 hy.2⟩
theorem w844004 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, w632332 n₀ n₀' n₁ n₁' (z v)) (s) : w632332 n₀ n₀' n₁ n₁' (v812354 p C z s) :=
  ⟨w941638 C s T.w485235 fun v w573381 => (hz v w573381).1, w941638 C s T.w542027 fun v w573381 => (hz v w573381).2⟩
private theorem w942380 (hx : w903466.w478944 n₀ n₀' x) (c : ℝ≥0) : w903466.w478944 n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.w485235 hx (T.keep.smul c)
theorem shift (hx : w903466.w478944 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [w658576, w661912 (c • n₀), w478944.v084743 (w586972 T.w485235 c) (hx.v391426 c) ((T.keep.smul c).v391426 c)]
theorem v084743 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.w365343 hx hy).1, T.shift hy.1, w478944.v084743 (w586972 T.w542027 c) (hx.2.v391426 c) (hy.2.v391426 c),
    w478944.v084743 (w586972 T.w485235 c) (hx.1.v391426 c) ((T.w942380 hy.1 c).v391426 c)]
theorem w933315 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    w478944.w933315 (w586972 T.w485235 c) ((T.w942380 hx.1 c).v391426 c) ((T.w942380 hy.1 c).v391426 c),
    w478944.w933315 (w586972 T.w542027 c) (hx.2.v391426 c) (hy.2.v391426 c)]
theorem w703333 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.w365343 hx hy).1, w478944.v084743 (w586972 T.w542027 c) (hx.2.v391426 c) (hy.2.v391426 c),
    w661912 x (y ⊞₂ c • n₁),
    w478944.v084743 (w586972 T.w485235 c) ((T.w942380 hy.1 c).v391426 c) (hx.1.v391426 c), w661912 (c • n₀) x,
    w661912 (c • n₁) y, w661912]
theorem w554839 (hx : w903466.w478944 n₀ n₀' x) : w530770 x (n₀ ⊞₂ n₁) = w530770 x n₀ + w530770 x n₁ := by
  rw [w661912, w478944.w828581 T.w485235 T.keep hx, add_comm]
theorem w708455 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, w632332 n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    v812354 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [w996528 C s fun v w573381 => T.shift (hz v w573381).1 c, w201735 C s T.w485235 fun v w573381 => T.w942380 (hz v w573381).1 c,
    w201735 C s T.w542027 fun v w573381 => (hz v w573381).2, T.shift (T.w844004 hz s).1]
end v033979

theorem w814126 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, w530770 (z v) n = 0 ∧ w530770 (z v) n' = 0) (s) : w530770 (v812354 p C z s) n = 0 := by
  have a := w516692 (z := z) C s n
  have b := w516692 (z := z) C s n'
  rw [Finset.sum_eq_zero fun v w573381 => (h v w573381).1] at a
  rw [Finset.sum_eq_zero fun v w573381 => (h v w573381).2] at b
  linarith [w677269 hn (v812354 p C z s)]

theorem w766684 : w485894 p 0 := w485894.const 0
theorem v154376 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : w485894 p γ) (h' : w485894 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨w766448, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp w766448).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section w052702
variable (B : w052702 p M) {d d' : v954643 p} {a b a' b' : ℝ → ℝ≥0}
theorem w646749 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.w306921 w766684 0 hd
theorem w893645 (ha : w485894 p a) (ha' : w485894 p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : w485894 p a) (hb : w485894 p b) => v154376 B.w122488 ha hb
  rw [v758105, ← w206583, ← w206583, B.w418773 ha ha hd, B.w418773 ha' ha' hd, B.w418773 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem w864353 (hd : d ≠ 0) : w848504 {x | ∃ a, w485894 p a ∧ B.F a d = x} where
  zero := ⟨0, w766684, w646749 B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.w306921 ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.w793539 ha hb hd⟩
theorem w484499 (hd : LinearIndependent (ZMod p) ![d, d']) (ha : w485894 p a) (hb : w485894 p b)
    (ha' : w485894 p a') (hb' : w485894 p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (w243425 (w864353 B (hd.ne_zero 0)) (w864353 B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.w219161 ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end w052702

end w357961.w080701.w159237
