import P.M33054
import P.M47845

set_option autoImplicit false
noncomputable section
namespace w581521.N.w931005
open Matrix Complex Filter Topology w581521.L
open NormedSpace (exp)
variable {D : w063846} {m : ℕ} (N : Fin m → w295602 D.n ℤ)

theorem w488112 (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    v337716 (∑ j, (z j).re • w729349 (w684624 (N j))) + I • v337716 (∑ j, (z j).im • w729349 (w684624 (N j))) :=
  funext fun i => Complex.ext (by simp [v337716, w729349, w684624]) (by simp [v337716, w729349, w684624])
theorem w174531 (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • v337716 (∑ j, t j • w729349 (w684624 (N j))) :=
  funext fun i => Complex.ext (by simp [v337716, w729349, w684624]) (by simp [v337716, w729349, w684624])
theorem w737859 (x : w295602 D.n ℤ) : ad D.L ℝ (w729349 (w684624 x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, w729349, w684624, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : w295602 D.n ℝ} (M : w271337 D) (m0 : x₀ ∈ D.X) (T : A.w279396 (v401834 D x₀) x₀ E w)
include M m0 T
theorem w823203 {a b c : w295602 D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (v337716 a) * ad D.L ℂ (v337716 b) * ad D.L ℂ (v337716 c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.w778835 (M.w646030 x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [w108612, w108612, w108612]
  exact ⟨this, k⟩

variable (hN : ∀ j, w729349 (w684624 (N j)) ∈ A.v458626 (w374330 D) (v401834 D x₀) x₀ w 0)
include hN
theorem w067924 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.w085426 (hN i).1 (hN j).1
  have b := (w823203 M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [w737859, w737859, w737859, ← map_mul, ← map_mul] at b
  rw [w737859, show w729349 (w684624 (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (w113447 : ∀ x ∈ D.X, ∀ Y ∈ A.v458626 (w374330 D) (v401834 D x₀) x₀ w 0, ∃ y, D.w062698 (I • v337716 Y) x y ∧
  A.w553413 (w374330 D) (v401834 D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include w113447
theorem v585129 (ev : w216394) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.w062698 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • w729349 (w684624 (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.w796084 hN h
  rw [w488112]
  generalize ∑ j, (z j).re • w729349 (w684624 (N j)) = S at a
  generalize ∑ j, (z j).im • w729349 (w684624 (N j)) = Y at b
  obtain ⟨y, k, -⟩ := w113447 x hx Y b
  have c : ad D.L ℂ (v337716 S) *ᵥ v337716 Y = 0 := (w427907 S Y).trans ((congrArg v337716 (T.w085426 a b.1)).trans (map_zero (w228811 _)))
  have e : D.e2 (v337716 S + I • v337716 Y) = D.e2 (v337716 S) * D.e2 (I • v337716 Y) := (congrArg w651116 (w512220 _ _)).trans (w451417
    (sub_eq_zero.1 (by rw [← w343292, mulVec_smul, c, smul_zero, w611040]))
    (by simp only [w758509, Matrix.mul_smul, Matrix.smul_mul, (w823203 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [w758509, Matrix.mul_smul, (w823203 M m0 T a a b.1).2, smul_zero]))
  have := w601178 (g := D.e2 (I • v337716 Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (w823203 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem w236842 (w109143 : w781405) (w353001 : w563564) {K : Set (w295602 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.w062698 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := w353001 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.w796084 hN h
  obtain ⟨y', k', q⟩ := w113447 x (cp.2 hx) _ b
  rw [w174531] at k
  obtain rfl := (((w109143 D).2.2 x (cp.2 hx)).2.2.2 _ y ((w109143 D).1 _ (by
    rw [w758509, smul_pow, pow_three' (ad D.L ℂ _), (w823203 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [w128473] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • w729349 (w684624 (N j)) from
    funext fun i => by simp [w729349, w684624, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN w113447
theorem v519385 (s2 : w810138.w649985) (w109143 : w781405) (sp : w701412) (sl : w310994) (tr : w033972) (ev : w216394) (lt : LT) (w353001 : w563564) (cn : w731612) :
    w964983.w930604 := fun D P c U y₁ 𝒰 c0 w962180 h => by
  have M : w271337 D := w293545 sp sl tr ev lt
  obtain ⟨φ, R⟩ := w022064 (D := D)
  obtain ⟨bs, χ, C, w773159, h0, w293067⟩ := v040221 s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, w337210, w097175, v0, vr, w057762, hs, w113447, fin⟩ := M.v044035 bs 𝒰 c0 h0 (S := w398963 U) (w383338 w962180.2.1)
    (w922871 w962180.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, w293067 y k.2⟩) R w773159
  obtain ⟨p1, p2, w042049, w182631⟩ := T.v477196 (M.w646030 x₀ m0) rfl w337210
  have cp : IsCompact (D.v460018 U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.v460018 U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((w398963 U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.w498032, a.K = D.v460018 U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → w295602 D.n ℝ →ₗ[ℝ] ℝ), (∀ j, w684624 (a.N j) ∈ U' ∧ w729349 (w684624 (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ w398963 U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ w398963 U', v = ∑ j, c j v • w729349 (w684624 (a.N j)) := fun U' le => by
    have e : ∀ k, w398963 (w582664 (V k) ⊓ U') = V k ⊓ w398963 U' := fun k => by rw [w442435, w058698 (w057762 k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => w582664 (V k) ⊓ U') s O (fun _ _ u _ v => ⟨w097175 u v.1, v.2⟩)
      (le_bot_iff.1 (w156905.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, w156905.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, w729349 (w684624 (N j)) ∈ A.v458626 (w374330 D) (v401834 D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, w067924 M m0 T hN, v585129 M m0 T hN w113447 ev, w236842 M m0 T hN w113447 w109143 w353001 cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, w752815, w488808, w032096, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, w246440, w747348, -, w462446⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (w925571 (w915505 m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (w042049 v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (w747348 j).2) u⟩⟩,
    fun j => (a1 j).imp_right (w042049 _).2, w752815.le.trans Set.inter_subset_left, w752815.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    w752815 ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ w488808 w032096 a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, w780697, w991243, Y, u4, w801816, w287050⟩ => ⟨x, ⟨u1.1, w752815.ge ⟨⟨w780697, w991243⟩, u1.2⟩⟩, _, w801816, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact w182631 v
  · rw [w462446 v ⟨vr.ge u, w889875⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [w063846.w498032.w366591, w174531, ← a3 Y u4]
    exact w287050

end w581521.N.w931005
