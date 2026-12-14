module

public import P.M09897
import P.M23618
import P.M42680
import P.M37829

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open v287062
def w322473.v163401 {G G' : Type} [Group G] [Group G'] {S T : w456370 K G} (E : w322473 𝒰 S T) (ρ : G' →* G) :
    w322473 𝒰 (S.v163401 ρ) (T.v163401 ρ) :=
  { toExt := E.toExt.v163401 ρ, U := E.U, U' := E.U', w371122 := E.w371122, w851648 := E.w851648, w779923 := E.w779923
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem v970510.v311397 {N : I → w322504.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    v970510 𝒰 fun i => (x i).v311397 A :=
  w859841.w307669.w990939 (.of_forall fun i => w560912.w750666 (x i) A)
theorem w335341.w795797 {N : I → w322504.{0} K} {Ω} (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1) {x}
    (hx : v970510 𝒰 x) : Tendsto (fun i => w225675 (x i)) 𝒰 (𝓝 (w225675 (U.lim x))) := by
  have hsq := (U.w826453 h hx hx).sqrt
  simpa only [w206583, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), w225675] using hsq
namespace w322473
variable {G : Type} [Group G] {S T : w456370 K G} (E : w322473 𝒰 S T) {x : I → S.src.M.F}
  (hx : v970510 𝒰 x)
include hx
theorem w042979 (y : S.src.M.F) :
    Tendsto (fun n => w530770 (x n) y) 𝒰 (𝓝 (w530770 (E.U.lim x) (E.i.w392085 y))) := by
  rw [E.w555642]
  exact E.U.w826453 (fun _ => S.src.one) hx (v970510.const y)
theorem w254978 (y : S.src.M.F) :
    v970510 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.w392085 y := by
  rw [E.w555642]
  exact ⟨v970510.box (fun _ => S.src.one) hx (v970510.const y),
    E.U.w675445 (fun _ => S.src.one) hx (v970510.const y)⟩
theorem w684964 (y y' : S.src.M.F) :
    Tendsto (fun n => w316019 y y' (x n)) 𝒰 (𝓝 (w316019 (E.i.w392085 y) (E.i.w392085 y') (E.U.lim x))) :=
  ((E.w042979 hx y).add (E.w042979 hx y')).neg
theorem w124407 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).v311397 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).v311397 A))) := by
  rw [← E.U.w161453 (fun _ => S.src.one) A hx]
  exact E.U.w844922 (fun _ => S.src.one) hx (v970510.v311397 x A)
end w322473
end Ultra
variable [IsAlgClosed K]
theorem w811742 {N : I → w322504.{0} K} {Ω} (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, v970510 𝒰 (z s)) :
    Tendsto (fun i => w980156 fun s => z s i) 𝒰 (𝓝 (w980156 fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  have hy : ∀ v ∈ Finset.univ.map (v343061 (K := K) p), w904492.w307669 𝒰 (z (Function.invFun (v343061 p) v)) :=
    fun _ _ => hz _
  have ht := w000455 p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := w844592 p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [w980156, w590955, e] using U.w795797 h ht
variable {S T : w456370 K (w921064 p)} (E : w322473 𝒰 S T) {X : v287062 S.src.a} {ε : I → ℝ}
open w771171
omit [IsAlgClosed K] in
private theorem v996760.w193213 {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {η : ℝ} (Φ : v996760 X η)
    {j} (hj : j ≠ 0) : (Φ.H j).v008408 = Φ.H₀.v008408 := by
  obtain ⟨g, rfl⟩ := w830403.w484661 hj
  rw [← Φ.w985462 g _ (v107074 0)]
  exact w322504.w186187 _ _ _
omit [IsAlgClosed K] in
private theorem w723004 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, v996760 X (ε n)) {j} (hj : j ≠ 0) :
    v970510 𝒰 fun n => (Φ n).H j := by
  refine v970510.w575245 (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => v996760.w193213 (Φ n) hj
  refine (v970510.const (𝒰 := 𝒰) X.w725965 (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem v996760.w592314 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, v996760 X (ε n)) :
    ∃ Φ' : v996760 (X.w386463 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.v296260 = 1 := fun _ => S.src.one
  have t₀ := w723004 hε Φ (v107074 (p := p) 0)
  have hz := fun s =>
    E.w254978 (w723004 hε Φ (w888454 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    w985462 g j hj := by
      rw [E.w820520 _ (w723004 hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).w985462 g j hj)
    w524043 c j hc := congrArg E.U.lim (funext fun n => (Φ n).w524043 c j hc)
    tail A := by
      rw [w357956, w238948, add_zero]
      exact le_of_tendsto_of_tendsto' (E.w124407 t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [w357956, w178357]
      exact le_of_tendsto_of_tendsto' (((E.U.w795797 one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.w557434 one t₀).abs hε fun n => (Φ n).mean
    w403448 i hi := le_of_tendsto_of_tendsto' (E.w684964 t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).w403448 i hi
    w070766 := by
      have := (((E.w042979 t₀ (X.f 0)).add (E.w042979 t₀ (X.f 1))).sub_const
        ((p + 1) * w225675 (X.f 0) ^ 2)).abs
      rw [show (X.w386463 E.i).f 0 = E.i.w392085 (X.f 0) from rfl, w178357]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).w070766
    w284285 := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((w811742 E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).w284285
      simp only [fun s => (hz s).2, w145791] at key
      rw [w592845]
      simpa only [v287062.f, v287062.h, w980612, w779975, w178357] using key }, fun _ => rfl⟩
theorem v996760.w645728 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, v996760 X (ε n)) :
    ∃ Φ' : v996760 (X.w386463 E.i) 0,
      (v970510 𝒰 (fun n => (Φ n).w283160) ∧ Φ'.w283160 = E.U.lim fun n => (Φ n).w283160) ∧
      (v970510 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).w743117 G (ε n)) → Φ'.w743117 (G.w386463 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).v010796 (ε n) Z) → Φ'.v010796 0 (E.i.w392085 Z)) ∧
      ∀ Y, (∀ n, (Φ n).v973332 (ε n) Y) → Φ'.v973332 0 (Y.w386463 E.i) := by
  obtain ⟨Φ', w763155⟩ := v996760.w592314 E hε Φ
  have t₀ := w723004 hε Φ (v107074 (p := p) 0)
  have w004413 : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := w763155 _
  have tb := E.U.w002824 (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).w800454)
    (fun k n => v996760.w193213 (Φ n) (v107074 k)) (by simp only [← w763155]; exact Φ'.w800454)
  have hb := E.w254978 tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.w254978 t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z w512847 hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← w763155] at tb
    simp only [v996760.w283160, v996760.b]
    rw [hb.2, tb.2, w145791]
    rfl
  · simp only [v996760.sig, hs.2, w145791, w064033, w004413]
  · rw [w004413]
    exact le_of_tendsto_of_tendsto' (E.w684964 t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.w628572 0 Z := (w391645 E.i.hom (E.i.w553964 Unit)).1 hk
    simp only [w980612, w177984, w178357, w004413]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.w042979 t₀ Z) fun n => w512847 n hk'
  · have hk' : X.w628572 0 (Y.f 0) := (w391645 E.i.hom (E.i.w553964 Unit)).1 hk
    simp only [w592845, v287062.f, v287062.h, w980612, w779975, ← w151272, w178357, w004413]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.w042979 t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end w357961.w080701
