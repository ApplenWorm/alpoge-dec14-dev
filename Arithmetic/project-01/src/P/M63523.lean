import P.M21129

set_option autoImplicit false
noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185
namespace w082748
variable {n N d : ℕ} {J : Type} {G₀ G : J → w704041 N} {g g' : w427199 N} {x : E N}
theorem w342563 (h : x ≠ 0) : w530770 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem w855738 (x : E N) : w314679 x = (w530770 x x)⁻¹ • vecMulVec x (star x) := Matrix.ext fun i j => by simp [w314679, vecMulVec_apply, div_eq_inv_mul]
theorem v089970 (h : x ≠ 0) (h' : g *ᵥ x ≠ 0) : (g * w314679 x * gᴴ).trace ≠ 0 ∧ (g * w314679 x * gᴴ).trace⁻¹ • (g * w314679 x * gᴴ) = w314679 (g *ᵥ x) := by
  rw [w855738 x, w855738, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_smul, trace_vecMulVec, dotProduct_comm, smul_smul, smul_eq_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (inv_ne_zero (w342563 h)), one_mul]
  exact ⟨mul_ne_zero (inv_ne_zero (w342563 h)) (w342563 h'), rfl⟩
theorem nz (e : ∀ x, g' *ᵥ g *ᵥ x = x) (h : x ≠ 0) : g *ᵥ x ≠ 0 := fun z => h (by rw [← e x, z, mulVec_zero])
theorem v182749 {M₀ M : Type} [TopologicalSpace M₀] [TopologicalSpace M] {ε₀ : M₀ → w427199 N} {ε : M → w427199 N} (h₀ : w826602 G₀ ε₀) (h : w826602 G ε) (e : ∀ x, g' *ᵥ g *ᵥ x = x)
    (c : ∀ x ∈ v439092 G₀, g *ᵥ x ∈ v439092 G) : ∃ φ : M₀ → M, Continuous φ ∧ ∀ m, ∀ x ≠ 0, w314679 x = ε₀ m → w314679 (g *ᵥ x) = ε (φ m) := by
  choose x m p using fun m => h₀.2.le ⟨m, rfl⟩
  choose φ q using fun i => h.2.ge ⟨_, c _ (m i), rfl⟩
  have a := fun i => v089970 (m i).1 (nz e (m i).1)
  simp only [p, ← q] at a
  have k : Continuous fun i => g * ε₀ i * gᴴ := (continuous_const.matrix_mul h₀.1.continuous).matrix_mul continuous_const
  exact ⟨φ, h.1.continuous_iff.2 (((k.matrix_trace.inv₀ fun i => (a i).1).smul k).congr fun i => (a i).2), fun i y o w => by rw [← (v089970 o (nz e o)).2, w, (a i).2]⟩
theorem w664767 {p : E n → E N} {y : E n} (h : w566318 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1
theorem w729444 (e : ∀ x, g' *ᵥ g *ᵥ x = x) {p : E n → E N} {y : E n} (h : w566318 p y) : w566318 (fun y => g *ᵥ p y) y := by
  let L := LinearMap.toContinuousLinearMap g.mulVecLin
  refine ⟨(L.analyticAt _).comp h.1, fun a w z => h.2 a w (not_not.1 fun o => nz e o ?_)⟩
  rw [show fderiv ℂ (fun y => g *ᵥ p y) y = _ from (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv] at z
  rw [mulVec_add, mulVec_smul]
  exact z
theorem up (t : w736837) {Z : w990568 n} {ε : Z.M → w427199 N} (h : v547096 d G Z ε) (c : w289150 n Z.M) (p : E n → E N) (x : Z.M) : w478944 G ε c p x ↔ w548065 ε c p x :=
  ⟨fun a => ((t n N d J _ G ε c c p p x).1 a).1, fun a => ((h.w499379 _).1 (Z.w499379 x) x (mem_chart_source _ x)).elim fun p' b =>
    ((t n N d J _ G ε c _ p p' x).2 a ((t n N d J _ G ε _ c p' p x).1 b).1).1 h.form b⟩
end w082748
open w082748
theorem w439393 : w736837 → w709329 → w068248 := fun t cl n N d J G₀ G Z₀ Z ε₀ ε g h₀ h dg c => by
  have e : ∀ x, g⁻¹ *ᵥ g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ dg.isUnit, one_mulVec]
  have e' : ∀ x, g *ᵥ g⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ dg.isUnit, one_mulVec]
  obtain ⟨φ, a, b⟩ := v182749 h₀.lines h.lines e fun x => (c x).1
  obtain ⟨ψ, a', b'⟩ := v182749 h.lines h₀.lines e' fun x m => (c _).2 ((e' x).symm ▸ m)
  let Φ : Z₀.M ≃ₜ Z.M := ⟨⟨φ, ψ, fun m => (h₀.lines.2.le ⟨m, rfl⟩).elim fun x w => h₀.lines.1.injective (by rw [← b' _ _ (nz e w.1.1) (b m x w.1.1 w.2), e, w.2]),
    fun m => (h.lines.2.le ⟨m, rfl⟩).elim fun x w => h.lines.1.injective (by rw [← b _ _ (nz e' w.1.1) (b' m x w.1.1 w.2), e', w.2])⟩, a, a'⟩
  have k : ∀ (c : w289150 n Z.M) p x, w478944 G₀ ε₀ (v037707 Φ c) p x ↔ w478944 G ε c (fun y => g *ᵥ p y) (Φ x) := fun c p x => by
    rw [up t h₀, up t h]
    refine ⟨fun w => ⟨w.1.2, w.2.mono fun y u => ⟨w729444 e u.1, (b _ _ (w664767 u.1) u.2).trans (congrArg ε (Φ.apply_symm_apply _))⟩⟩, fun w => ⟨⟨trivial, w.1⟩, w.2.mono fun y u => ?_⟩⟩
    have := And.intro (w729444 e' u.1) (b' _ _ (w664767 u.1) u.2)
    simp only [e] at this
    exact this
  have l : ∀ c : w289150 n Z.M, w660551 c ↔ w660551 (v037707 Φ c) := fun c => by
    rw [h.w499379, h₀.w499379]
    refine ⟨fun w x m => (w _ m.2).elim fun p u => ⟨fun y => g⁻¹ *ᵥ p y, (k c _ x).2 (by simp only [e']; exact u)⟩, fun w x m => ?_⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact (w x ⟨trivial, m⟩).elim fun p u => ⟨_, (k c p x).1 u⟩
  refine ⟨Φ, fun z => (l _).1 (Z.w499379 z), cl n N d J G₀ G Z₀ Z ε₀ ε Φ g h₀ h fun x => ?_, fun c => ⟨l c, k c⟩⟩
  have m := mem_chart_source (E n) (Φ x)
  have o := (l _).1 (Z.w499379 (Φ x))
  obtain ⟨p, u⟩ := (h₀.w499379 _).1 o x ⟨trivial, m⟩
  refine ⟨_, _, p, _, o, Z.w499379 _, u, (k _ p x).1 u, w342563 (nz e (w664767 u.2.self_of_nhds.1)),
    (eventually_eventually_nhds.2 ((chartAt (E n) (Φ x)).eventually_right_inverse' m)).mono fun y w => contDiffAt_id.congr_of_eventuallyEq (w.mono fun z w => ?_)⟩
  exact (congrArg _ (Φ.apply_symm_apply _)).trans w
end w675311.w776185
