import P.M61239

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185
namespace w193701
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n} {K : v827334 G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.w140551 X a) (h' : K.w140551 Y b) : K.w140551 (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem v121055 (h : K.w140551 X a) (h' : K.w140551 Y b) : K.w140551 (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.w140551 X a) : K.w140551 (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem v665726 : K.w140551 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.w140551 X a) (m : ℕ) : K.w140551 (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem v584265 (h : K.w140551 X a) (h' : K.w140551 Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem v509967 [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem w865567 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.w323049 f y = G.w323049 f' y := by
  simp only [w451715.w323049, w044465, h.fderiv_eq]
theorem w632751 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.w317159 f y = G.w317159 f' y := by
  simp only [w451715.w317159, v024928, h.fderiv_eq]
theorem w392706 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.w544493 f y = G.w544493 f' y := by
  rw [w451715.w544493, w865567 h, w632751 h]; rfl
theorem w136439 (s s' : K.S) (c : w289150 n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [w451715.rep, map_sub, Pi.sub_apply]

theorem v537254 [FiniteDimensional ℂ V] (w792351 : w451153) (w172155 : w544336) (w557516 : w779446) (w926895 : w143577)
    (hN : K.w140551 K.P.N fun _ => G.N) (hh : K.w140551 K.P.h fun _ => G.h) (hL : K.w140551 K.P.L fun x => G.L (Z.g x))
    (hΛ : K.w140551 K.P.Λ fun x => G.Λ (Z.g x)) (hgr : w409929 K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : w289150 n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.w544493 (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (w646849 Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.w544493 (fun z => G.L (w646849 Z.g c z) (f z)) (c x) = G.L (w646849 Z.g c (c x)) (G.w544493 f (c x))) : K.P.w921563 := by
  have w285968 := fun x => w172155 n V G (Z.g x) (Z.pos x)
  have w924829 := fun x => w557516 n V G (Z.g x) (Z.pos x)
  have w278414 : G.w138923 G.N G.N := (w792351 n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨v584265 (v121055 (mul hL hΛ) (mul hΛ hL)) hh fun x => (w285968 x).1.w921594,
      v584265 (v121055 (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (w285968 x).1.hL,
      v584265 (v121055 (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (w285968 x).1.hΛ,
      _, v584265 (pow hΛ _) v665726 fun x => v509967 (w285968 x).1.nil⟩,
    v584265 (mul hN hL) (mul hL hN) fun x => (w285968 x).2.1, v584265 (mul hN hΛ) (mul hΛ hN) fun x => (w285968 x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, w278414]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (w924829 x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (w285968 x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (w924829 x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := w926895 n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, w392706 (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [w451715.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, w392706 (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, w136439, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, w392706 (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.w685942 r)) c (c x) = G.w323049 (G.rep (K.ι r) c) (c x) - G.w317159 (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [w136439, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, w392706 (h2.mono fun y hy => (hy r).2.2.1)]
      exact (w926895 n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.w685942 s) - K.P.w685942 (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [w136439, (h0 _).2.2.1, hc, hc, w865567 hn, w632751 hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end w193701
end w675311.w776185
