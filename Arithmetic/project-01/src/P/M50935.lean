import P.M26909
import P.M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185
namespace w869872
variable {n : ℕ}

theorem w059609 (A : E n →L[ℝ] E n) {g : w427199 n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (v511422 A)ᵀ = ((v511422 A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem w581493 {g g' : w427199 n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem v957874 {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    v024928 k (fun z => φ z + a * ψ z) y = v024928 k φ y + a * v024928 k ψ y ∧
      w044465 k (fun z => φ z + a * ψ z) y = w044465 k φ y + a * w044465 k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [v024928, w044465, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem w859694 {g g' : E n → w427199 n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : w693941 g θ y) (p' : w693941 g' θ' y) (a : ℂ) :
    w693941 (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => v957874 (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem w620751 {g g' : E n → w427199 n} {θ : E n → Fin n → ℂ} {y : E n} (p : w693941 g θ y) (e : g =ᶠ[𝓝 y] g') :
    w693941 g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem w129026 (L : w056416) {g : E n → w427199 n} {θ : E n → Fin n → ℂ} {y : E n} (p : w693941 g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.w979360 n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : w990568 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : w289150 n Z.M} {c' : w289150 n X.M} {z : Z.M}

theorem rep (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (v807956 ψ c c') (c z)) (w646849 X.g c' (v807956 ψ c c' (c z))) =
      w646849 (fun z => pull (v797047 ψ z) (X.g (ψ z))) c (c z) := by
  rw [v972529.w882759 h.2.2.1, w646849, w646849, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.w400965 n).1 _ (v972529.w422065 C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.w400965 n).1 _ (v972529.w263984 C hψ z)).2.2.2.2.2 _).1,
    v972529.v233583 C hψ h]

theorem w250974 (C : v285448) (P : w883078) (hψ : v607959 ψ F) (hc : w660551 c) (hz : z ∈ c.source) :
    ∃ θ, w693941 (w646849 (fun z => pull (v797047 ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.w250974 (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← v972529.w882759 (c := c) hz] at h3
  exact ⟨_, w620751 (P n _ θ _ _ (v972529.w499379 C hψ h) h3) (v972529.w486100 hz ((v972529.w264126 hψ.1 h).mono fun _ q => rep C hψ q))⟩

end w869872

theorem w060132 : v285448 → w750898 → w883078 → w922719 → w790365 := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => w869872.w581493 (w869872.w059609 _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (v797047 ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.w250974 z
    obtain ⟨θ', h4⟩ := w869872.w250974 C P hψ h1 h2
    exact ⟨c, _, h1, h2, w869872.w620751 (w869872.w859694 h4 h3 ε) (Eventually.of_forall fun y => (w624980.w296842 _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := w869872.w250974 C P hψ (Z.w499379 z) (mem_chart_source _ z)
    exact ⟨_, Z.w499379 z, mem_chart_source _ z, w869872.w129026 C.tow056416 h⟩

end w675311.w776185
