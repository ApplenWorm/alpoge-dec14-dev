module

public import P.M89851

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w736061 w042895 w848504 v090231 w771558 w406516)
export _root_.w357961.w080701 (w275538 w228926 w269580 w737623 v343061)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w159237
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

private theorem w737623 (u : OnePoint (ZMod p)) : Function.invFun (v343061 p : OnePoint (ZMod p) ↪ OnePoint (w702044 p)) (v343061 p u) = u :=
  Function.leftInverse_invFun (v343061 p).injective u

private theorem w570511 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v

section w334822

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem w421938 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) :
    ∀ v ∈ C.map (v343061 p), w560912.w746031 n n' (z (Function.invFun (v343061 (K := w702044 p) p) v)) := by
  intro v w573381
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
  rw [w570511]
  exact (w560912.w880964.w083920 hn).2 (hk u hu)

theorem w996528 (h : ∀ v ∈ C, z v = z' v) : v812354 p C z s = v812354 p C z' s := by
  unfold v812354
  exact w771558 _ _ _ _ _ fun v w573381 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381; rw [w737623]; exact h u hu

theorem w928192 : dist (v812354 p C z s) (v812354 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold v812354
  refine (w228926 _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, w737623]

theorem w516692 (u : M.F) : ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  unfold v812354
  refine le_of_eq_of_le ?_ (w269580 _ _ _ _ u)
  simp only [Finset.sum_map, w737623]

theorem w941638 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) :
    w903466.w478944 n n' (v812354 p C z s) := by
  unfold v812354
  refine (w560912.w880964.w083920 hn).1 (w275538 _ _ _ _ hn fun v w573381 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
  rw [w737623]; exact (w560912.w880964.w083920 hn).2 (hk u hu)

theorem w201735 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, w903466.w478944 n n' (z v)) (c : ℝ≥0) :
    v812354 p C (fun v => z v ⊞₂ c • n) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold v812354
  have := w406516 p _ (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) hn (fun v w573381 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
    rw [w737623]; exact (w560912.w880964.w083920 hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end w334822

structure v033979 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  w485235 : n₀ ⊞₂ n₀' = 0
  w542027 : n₁ ⊞₂ n₁' = 0
  keep : w903466.w478944 n₀ n₀' n₁

def w632332 (n₀ n₀' n₁ n₁' x : M.F) : Prop := w903466.w478944 n₀ n₀' x ∧ w903466.w478944 n₁ n₁' x

namespace v033979

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : v033979 n₀ n₀' n₁ n₁')

include T

private theorem w942380 (hx : w903466.w478944 n₀ n₀' x) (c : ℝ≥0) : w903466.w478944 n₀ n₀' (x ⊞₂ c • n₁) :=
  w478944.box T.w485235 hx (T.keep.smul c)

theorem w365343 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) : w632332 n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨w478944.box T.w485235 hx.1 hy.1, w478944.box T.w542027 hx.2 hy.2⟩

theorem w844004 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, w632332 n₀ n₀' n₁ n₁' (z v)) (s) : w632332 n₀ n₀' n₁ n₁' (v812354 p C z s) := by
  exact ⟨w941638 C s T.w485235 fun v w573381 => (hz v w573381).1, w941638 C s T.w542027 fun v w573381 => (hz v w573381).2⟩

theorem shift (hx : w903466.w478944 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [w658576, w661912 (c • n₀), (w478944.v084743 (w586972 T.w485235 c) (hx.v391426 c) ((T.keep.smul c).v391426 c)).symm]

theorem v084743 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (w478944.box T.w485235 hx.1 hy.1), T.shift hy.1, w478944.v084743 (w586972 T.w542027 c) (hx.2.v391426 c)
    (hy.2.v391426 c), w478944.v084743 (w586972 T.w485235 c) (hx.1.v391426 c)
    ((w478944.box T.w485235 hy.1 (T.keep.smul c)).v391426 c)]

theorem w933315 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, w478944.w933315 (w586972 T.w485235 c) ((w478944.box T.w485235 hx.1 (T.keep.smul c)).v391426 c)
    ((w478944.box T.w485235 hy.1 (T.keep.smul c)).v391426 c), w478944.w933315 (w586972 T.w542027 c) (hx.2.v391426 c)
    (hy.2.v391426 c)]

theorem w703333 (hx : w632332 n₀ n₀' n₁ n₁' x) (hy : w632332 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (w478944.box T.w485235 hx.1 hy.1), w661912 (c • n₀) x, w661912 (c • n₁) y, w661912 (x ⊞₂ c • n₀),
    ← w478944.v084743 (w586972 T.w485235 c) ((w478944.box T.w485235 hy.1 (T.keep.smul c)).v391426 c) (hx.1.v391426 c),
    w661912 (y ⊞₂ c • n₁) x, ← w478944.v084743 (w586972 T.w542027 c) (hx.2.v391426 c) (hy.2.v391426 c)]

theorem w554839 (hx : w903466.w478944 n₀ n₀' x) : w530770 x (n₀ ⊞₂ n₁) = w530770 x n₀ + w530770 x n₁ := by
  rw [w661912, w478944.w828581 T.w485235 T.keep hx, add_comm]

theorem w708455 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, w632332 n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    v812354 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [w996528 (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v w573381 => T.shift (hz v w573381).1 c]
  have h1 := w201735 (z := fun v => z v ⊞₂ c • n₁) C s T.w485235
    (fun v w573381 => w478944.box T.w485235 (hz v w573381).1 (T.keep.smul c)) c
  have h2 := w201735 (z := z) C s T.w542027 (fun v w573381 => (hz v w573381).2) c
  rw [h1, h2, ← T.shift (T.w844004 hz s).1]

end v033979

theorem w814126 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, w530770 (z v) n = 0 ∧ w530770 (z v) n' = 0) (s) : w530770 (v812354 p C z s) n = 0 := by
  have h1 := w516692 C s n (z := z)
  have h2 := w516692 C s n' (z := z)
  rw [Finset.sum_eq_zero fun v w573381 => (h v w573381).1] at h1
  rw [Finset.sum_eq_zero fun v w573381 => (h v w573381).2] at h2
  have h3 := w941638 C s hn fun v w573381 => (by simp [w903466.w478944, (h v w573381).1, (h v w573381).2] : w903466.w478944 n n' (z v))
  unfold w903466.w478944 at h3; linarith

theorem w766684 : w485894 p 0 := by
  exact w485894.const 0

theorem v154376 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : w485894 p γ) (h' : w485894 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem w241507 {d d' : v954643 p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → w042895 p, (∀ α, w736061 p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : v954643 p →ₗ[ZMod p] v954643 p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have w573381 : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, w573381]⟩
  · simpa [hπ, w573381] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section w052702

variable (B : w052702 p M) {d d' : v954643 p} {a b a' b' : ℝ → ℝ≥0}

theorem w646749 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.w306921 w766684 0 hd

private theorem w864353 (hd : d ≠ 0) : w848504 {x | ∃ a, w485894 p a ∧ B.F a d = x} := by
  refine ⟨⟨0, w766684, w646749 B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.w306921 ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.w793539 ha hb hd⟩

theorem w893645 (ha : w485894 p a) (ha' : w485894 p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, w485894 p g → w485894 p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => v154376 B.w122488 hg hg'
  rw [w903466.v758105, ← w903466.w206583, ← w903466.w206583, B.w418773 ha ha hd, B.w418773 ha' ha' hd, B.w418773 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem w484499 (hd : LinearIndependent (ZMod p) ![d, d']) (ha : w485894 p a) (hb : w485894 p b)
    (ha' : w485894 p a') (hb' : w485894 p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, w759043⟩ := w241507 hd
  obtain ⟨K, hK, hm, -⟩ := B.w084757 ![d, d'] φ hφ w759043
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → w530770 (x ⊞₂ y) z = w530770 x z + w530770 y z := @fun x y z hx hy hz => by
    rw [w044525, hK.add _ hx _ hy _ hz, w044525 z x, w044525 z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have w694113 := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at w694113
  simp only [w903466.v758105, ← w903466.w206583]
  rw [e1, e2, w694113]
  linarith [B.w219161 ha hb hd, B.w219161 ha hb' hd, B.w219161 ha' hb hd, B.w219161 ha' hb' hd, w044525 (B.F b d') (B.F a d),
    w044525 (B.F b' d') (B.F a' d), w044525 (B.F b d') (B.F a' d), w044525 (B.F a' d) (B.F a d), w044525 (B.F b' d') (B.F b d')]

end w052702

end w357961.w534253.w357961.w080701.w159237
