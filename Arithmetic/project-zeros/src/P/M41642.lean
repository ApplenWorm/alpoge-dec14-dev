module
public import P.M27062

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace w357961.w080701.w755553
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem w500313 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ v129527 s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ w882759 s S := Submodule.subset_span ⟨r, x, w228450.1 hr, hx, rfl⟩

theorem w579431 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ v129527 s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ w882759 s S) : f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨r, x, hr, hx, rfl⟩ := hw; exact h r (w228450.2 hr) x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw

theorem w771770 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ v129527 s) {w}
    (hw : w ∈ w882759 s S) : r • w ∈ w882759 s S :=
  w579431 (r • LinearMap.id) (w882759 s S) (fun r' hr' x hx => by
    simpa [TensorProduct.smul_tmul'] using w500313 (mul_mem hr hr') hx) hw

theorem w172698 {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ w882759 s S) : f.baseChange (RatFunc K) w ∈ w882759 s S' :=
  w579431 _ _ (fun r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using w500313 hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem w926618 (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, LinearMap.liftBaseChange_tmul, Algebra.smul_def, mul_comm]
theorem w169297 {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ w882759 s S) :
    co φ w ∈ v129527 s :=
  w579431 (co φ) (Subalgebra.toSubmodule (v129527 s)) (fun r hr x _ => by
    rw [w926618]; exact Subalgebra.smul_mem _ hr _) hw
theorem w169741 {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, w455305 (f j) ⊗ₜ x j) = w455305 (∑ j, φ (x j) • f j) := by
  simp only [map_sum, w926618]
  exact Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def, RatFunc.algebraMap_C]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem w269730 (c : K) : w559344 c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem w296919 (h : w559344 c w x) (h' : w559344 c w' x') : w559344 c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
theorem w202111 {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, w559344 c (w j) (x j)) : w559344 c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w269730 c
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using w296919 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem w570167 (h : w559344 c w x) : w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (w500313 (one_mem _) Submodule.mem_top) (w771770 (w575442 c c) hu)
theorem w940465 (c : K) (p : K[X]) (x : W) : w559344 c (w455305 p ⊗ₜ[K] x) (p.eval c • x) := by
  refine ⟨w455305 (p /ₘ (X - C c)) ⊗ₜ x, w500313 (w947661 c _) Submodule.mem_top, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  rw [map_add, map_mul, w139101, add_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  simp [RatFunc.algebraMap_C]
theorem w736080 (hw : w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K W)) : w559344 c (w317477 c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem w178631 (p : K[X]) (h : w559344 c w x) : w559344 c (w455305 p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := w296919 (w940465 c p x) (w736080 (w771770 (w947661 c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem w216455 (f : Module.End K W) (h : w559344 c w x) : w559344 c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, w172698 f (fun _ _ => Submodule.mem_top) hu,
    by simp [LinearMap.baseChange_tmul]⟩
end Val

def w156585 (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ v129527 (c : OnePoint K), ∃ x ∈ z a, w = w317477 c ^ (-a) • r ⊗ₜ x}

section w156585
variable {c : K} {z z' : ℤ → Submodule K W}
theorem w266198 (a : ℤ) {r : RatFunc K} (hr : r ∈ v129527 (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    w317477 c ^ (-a) • r ⊗ₜ x ∈ w156585 c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem w074875 (a : ℤ) {u} (hu : u ∈ w882759 (c : OnePoint K) (z a)) : w317477 c ^ (-a) • u ∈ w156585 c z :=
  w579431 (w317477 c ^ (-a) • LinearMap.id) (w156585 c z) (fun r hr x hx => by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using w266198 a hr hx) hu
theorem w857319 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ v129527 (c : OnePoint K), ∀ x ∈ z a, w317477 c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ w156585 c z) :
    f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨a, r, hr, x, hx, rfl⟩ := hw; rw [map_smul]; exact h a r hr x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw
theorem w477503 (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ w156585 c z) :
    f.baseChange (RatFunc K) w ∈ w156585 c z' :=
  w857319 _ _ (fun a r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using w266198 a hr (hf a x hx)) hw
theorem w558607 {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ w156585 c z) :
    w317477 c ^ R • w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K W) :=
  w857319 (w317477 c ^ R • LinearMap.id) (w882759 (c : OnePoint K) ⊤) (fun a r hr x hx => by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (w180051 c)]
      exact w771770 (w002398 c (by omega)) (w500313 hr Submodule.mem_top)
    · rw [hz a ha, Submodule.mem_bot] at hx
      simp [hx]) hw
theorem w663109 (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ w156585 c z) : w317477 c ^ (a - 1) * co φ w ∈ v129527 (c : OnePoint K) :=
  w857319 (w317477 c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (v129527 (c : OnePoint K))) (fun b r hr x hx => by
    rw [LinearMap.smul_apply, w926618, smul_smul, Subalgebra.mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (w180051 c)]
      exact mul_mem (w002398 c (by omega)) (Subalgebra.smul_mem _ hr _)) hw
end w156585

structure w380327 {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ w156585 (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ w882759 (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ w882759 OnePoint.infty (⊤ : Submodule K W)

namespace w380327
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem v034485 (h : w380327 b z c w) (hc : c' ≤ c) : w380327 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have h₁ := w771770 (w780337 (K := K) (a := c' - c) (by omega)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at h₁
theorem v288993 (h : w380327 b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    w380327 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => w477503 f (hf v) (h.node v),
    fun s hs => w172698 f (fun _ _ => Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact w172698 f (fun _ _ => Submodule.mem_top) h.infty
end w380327
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | w380327 b z c w}

end w357961.w080701.w755553
