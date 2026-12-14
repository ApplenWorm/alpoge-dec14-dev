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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open v287062
def w322473.v163401 {G G' : Type} [Group G] [Group G'] {S T : w456370 K G} (E : w322473 𝒰 S T) (ρ : G' →* G) :
    w322473 𝒰 (S.v163401 ρ) (T.v163401 ρ) :=
  { toExt := E.toExt.v163401 ρ, U := E.U, U' := E.U', w371122 := E.w371122, w851648 := E.w851648, w779923 := E.w779923
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem v970510.v311397 {N : I → w322504.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : v970510 𝒰 fun i => (x i).v311397 A :=
  w859841.w307669.w990939 (.of_forall fun i => w560912.w750666 (x i) A)
theorem w335341.w795797 {N : I → w322504.{0} K} {Ω} (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1) {x} (hx : v970510 𝒰 x) :
    Tendsto (fun i => w225675 (x i)) 𝒰 (𝓝 (w225675 (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  rw [← lim x hx]
  exact (V.w521594 Unit).w795797 hx
namespace w322473
variable {G : Type} [Group G] {S T : w456370 K G} (E : w322473 𝒰 S T) {x : I → S.src.M.F} (hx : v970510 𝒰 x)
include hx
theorem w042979 (y : S.src.M.F) : Tendsto (fun n => w530770 (x n) y) 𝒰 (𝓝 (w530770 (E.U.lim x) (E.i.w392085 y))) :=
  E.w555642 y ▸ E.U.w826453 (fun _ => S.src.one) hx (v970510.const y)
theorem w254978 (y : S.src.M.F) :
    v970510 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.w392085 y :=
  ⟨hx.box (fun _ => S.src.one) (v970510.const y), E.w555642 y ▸ E.U.w675445 (fun _ => S.src.one) hx (v970510.const y)⟩
theorem w684964 (y y' : S.src.M.F) :
    Tendsto (fun n => w316019 y y' (x n)) 𝒰 (𝓝 (w316019 (E.i.w392085 y) (E.i.w392085 y') (E.U.lim x))) :=
  ((E.w042979 hx y).add (E.w042979 hx y')).neg
theorem w124407 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).v311397 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).v311397 A))) :=
  E.U.w161453 (fun _ => S.src.one) A hx ▸ E.U.w844922 (fun _ => S.src.one) hx (v970510.v311397 x A)
end w322473
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem w811742 {N : I → w322504.{0} K} {Ω} (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, v970510 𝒰 (z s)) :
    Tendsto (fun i => w980156 fun s => z s i) 𝒰 (𝓝 (w980156 fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  have w615437 : ∀ v ∈ Finset.univ.map (v343061 (K := K) p), w560912.w307669 𝒰 (z (Function.invFun (v343061 p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), w980156, w590955]
  rw [w844592 p _ _ V (fun i => (h i).le) _ w615437]
  exact (V.w521594 Unit).w795797 (w000455 p _ _ (fun i => (h i).le) _ w615437)
variable {S T : w456370 K (w921064 p)} (E : w322473 𝒰 S T) {X : v287062 S.src.a} {ε : I → ℝ}
open w771171
omit [IsAlgClosed K] in
private theorem v996760.w193213 {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {η : ℝ} (Φ : v996760 X η) {j} (hj : j ≠ 0) :
    (Φ.H j).v008408 = Φ.H₀.v008408 := by
  obtain ⟨g, rfl⟩ := w830403.w484661 hj
  rw [← Φ.w985462 g _ (v107074 0)]
  exact w322504.w186187 _ _ _
omit [IsAlgClosed K] in
private theorem w723004 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, v996760 X (ε n)) {j} (hj : j ≠ 0) :
    v970510 𝒰 fun n => (Φ n).H j := by
  refine v970510.w575245 (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).w193213 hj
  obtain ⟨A, hA⟩ := v970510.const (𝒰 := 𝒰) X.w725965 (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem v996760.w592314 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, v996760 X (ε n)) :
    ∃ Φ' : v996760 (X.w386463 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.v296260 = 1 := fun _ => S.src.one
  have h₀ := w723004 hε Φ (v107074 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    w985462 g j hj := by simp only [E.w820520 _ (w723004 hε Φ hj), fun n => (Φ n).w985462 g j hj]
    w524043 c j hc := by simp only [fun n => (Φ n).w524043 c j hc]
    tail A := by
      rw [w357956, w238948]
      exact le_of_tendsto_of_tendsto' (E.w124407 h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [w357956, w178357]
      exact le_of_tendsto_of_tendsto' ((E.U.w795797 one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.w557434 one h₀).abs hε fun n => (Φ n).mean
    w403448 i hi := le_of_tendsto_of_tendsto' (E.w684964 h₀ _ _) hε fun n => (Φ n).w403448 i hi
    w070766 := by
      simp only [w980612, w178357]
      exact le_of_tendsto_of_tendsto' (((E.w042979 h₀ _).add (E.w042979 h₀ _)).sub_const _).abs hε
        fun n => (Φ n).w070766
    w284285 := ?_ }, fun _ => rfl⟩
  have label := fun s => E.w254978 (w723004 hε Φ (w888454 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := w811742 E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, w145791] at lim
  simp only [w592845, w980612, w178357]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).w284285
theorem v996760.w645728 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, v996760 X (ε n)) :
    ∃ Φ' : v996760 (X.w386463 E.i) 0,
      (v970510 𝒰 (fun n => (Φ n).w283160) ∧ Φ'.w283160 = E.U.lim fun n => (Φ n).w283160) ∧
      (v970510 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).w743117 G (ε n)) → Φ'.w743117 (G.w386463 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).v010796 (ε n) Z) → Φ'.v010796 0 (E.i.w392085 Z)) ∧
      ∀ Y, (∀ n, (Φ n).v973332 (ε n) Y) → Φ'.v973332 0 (Y.w386463 E.i) := by
  obtain ⟨Φ', hH⟩ := v996760.w592314 E hε Φ
  have h₀ := w723004 hε Φ (v107074 0)
  have w800454 : w055719 fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.w800454
  obtain ⟨w437151, w247234⟩ := E.U.w002824 (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).w800454)
    (fun k n => (Φ n).w193213 (v107074 k)) w800454
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [v996760.b, hH] using w247234.symm
  obtain ⟨w402545, w251668⟩ := E.w254978 w437151 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨w387776, w357551⟩ := E.w254978 h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨w402545, ?_⟩, ⟨w387776, ?_⟩, fun G hG i hi => ?_, fun Z w512847 hk => ?_, fun Y hY hk => ?_⟩
  · rw [v996760.w283160, hb, v287062.h, w779975, ← w145791]
    exact w251668.symm
  · rw [v996760.sig, v996760.H₀, hH, w064033, ← w145791]
    exact w357551.symm
  · rw [v996760.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.w684964 h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, w980612, w177984, w178357]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.w042979 h₀ Z)
      fun n => w512847 n ((w648786 E.i).1 hk)
  · simp only [hH, w592845, w980612, w779975, ← w151272, w178357]
    exact ge_of_tendsto' (((((E.w042979 h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((w648786 E.i).1 hk)

end w357961.w080701
