module

public import P.M41642

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace w357961.w080701.w755553
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def w343449 (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ v129527 s
abbrev w220534 (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def w325204 (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (w317477 c ^ n) (pow_ne_zero n (w180051 c))
def w637178 (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure w891620 {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, w343449 (b v : OnePoint K) r ∧ g = w220534 (κ v) * w812066 (w325204 (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → w343449 (s : OnePoint K) g
  infty : ∃ r, w343449 OnePoint.infty r ∧ g = r * w812066 (w637178 K G)

structure v208099 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends w769929 K W m where
  idem : ∀ i, π i * π i = π i
  w775305 : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  w405853 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  w415742 : ∀ g, (ϱ (w220534 g)).1 = (ρ g).1.baseChange (RatFunc K)
  w695117 : ∀ β, (ϱ (w427728 β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  w684371 : ∀ t : (RatFunc K)ˣ, (ϱ (w812066 t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  w448738 : ∀ s g, w343449 s g → ∀ S, tow769929.v240138 S → ∀ w ∈ w882759 s S, (ϱ g).1 w ∈ w882759 s S
  w401306 : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, w419391 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, w559344 c w x → w559344 c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace v208099
variable (R : v208099 K W m)
abbrev w455392 (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem w572359 (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem w807406 : R.tow769929.v240138 ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem w411950 (i j : ℤ) (w) : R.w455392 i (R.w455392 j w) = if i = j then R.w455392 j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.w775305 i j h]

theorem w742939 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.w455392 i w = w) :
    (R.ϱ (w812066 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.w684371, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.w411950, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, w455392, R.out i hi]; simp
    simp

variable {R}
theorem w620506 {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.tow769929.v240138 (z a)) {g}
    (hg : w343449 (c : OnePoint K) g) {w} (hw : w ∈ w156585 c z) : (R.ϱ g).1 w ∈ w156585 c z :=
  w857319 _ _ (fun a _ hr _ hx => w074875 a (R.w448738 _ g hg _ (hz a) _ (w500313 hr hx))) hw

theorem w340338 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ w156585 c z) :
    (R.ϱ (w220534 κ * w812066 (w325204 c n))).1 w ∈ w156585 c z' := by
  refine w857319 _ _ (fun a r hr x hx => ?_) hw
  rw [R.w572359, R.w684371, R.w415742, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : w317477 c ^ (-a) * ((w325204 c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      w317477 c ^ (-(a + n * (2 * i + 1))) := by
    rw [w325204, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (w180051 c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact w266198 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem w198604 (hg : w891620 b κ n G g) (hs : ∀ v a, R.tow769929.v240138 (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : w380327 b z c w) (hi : R.w455392 i w = w) : w380327 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.w448738 _ g (hg.off s h) _ R.w807406 _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.w572359]
    exact w340338 (hz v) (w620506 (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((w637178 K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [w637178, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.w572359, R.w742939 _ hi, ← map_smul, smul_smul, e]
    exact R.w448738 _ r hr _ R.w807406 _ hw.infty

variable (R b z) in
def w525295 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, w380327 b z (c - G * (2 * i + 1)) w ∧ R.w455392 i w = w}

theorem w793596 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.w455392 i w ∈ R.w525295 b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.w525295 b z G _).comap (R.w455392 i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.w411950, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact w380327.v288993 hw _ fun v a => hπ v a i

theorem w389801 (hs : ∀ v a, R.tow769929.v240138 (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.w525295 b z G c) : (R.ϱ (w812066 t * w427728 β)).1 w ∈ R.w525295 b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.w525295 b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.w525295 b z G c := by
    refine (Submodule.span_le (p := (R.w525295 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.v288993 _ fun v a => (hs v a l).2).v034485 ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.w405853, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.w525295 b z G c, (R.ϱ (w812066 t)).1 w ∈ R.w525295 b z G c := by
    refine (Submodule.span_le (p := (R.w525295 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.w742939 t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.w572359, R.w695117, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem w400259 (hg : w891620 b κ n G g) (hs : ∀ v a, R.tow769929.v240138 (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (w812066 t * w427728 β))).1 (R.w455392 i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.w572359]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (w389801 hs t β (w793596 (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := w198604 hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end v208099

end w357961.w080701.w755553
