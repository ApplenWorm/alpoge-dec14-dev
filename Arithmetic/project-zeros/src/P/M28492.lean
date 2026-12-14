module

public import P.M01480
import P.M07698
import P.M81099

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
structure w769929 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  w800359 : ∀ α, (ρ (w059592 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  w565457 : ∀ β, (ρ (w427728 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  w177433 : ∀ t : Kˣ, (ρ (w812066 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def w419391 (s : OnePoint K) (r : RatFunc K) : Prop :=
  s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def w882759 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, w419391 s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def w559344 (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ w882759 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem w223310 {s : OnePoint K} {r : RatFunc K} :
    w419391 s r ↔ r ∈ w669686.v675756 s :=
  w669686.w094739.symm
private theorem w500313 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W}
    (hr : r ∈ w669686.v675756 s) (hx : x ∈ S) : r ⊗ₜ x ∈ w882759 s S :=
  Submodule.subset_span ⟨r, x, w223310.2 hr, hx, rfl⟩
private theorem w448442 {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ w882759 s S) :
    w669686.v606587 (RatFunc K) f w ∈ w669686.v675756 s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [w669686.w071362]
    exact w669686.w560149 _ (w223310.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact w669686.w560149 a h
theorem w559344.v633342 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : w559344 c w x)
    (h' : w559344 c w x') : x = x' := by
  obtain ⟨v, w573381, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (w669686.v606587 (RatFunc K) f) e
  simp only [map_add, map_smul, w669686.w071362, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine w669686.w401102 (sub_mem (w448442 f hv') (w448442 f w573381)) ?_
  rw [map_sub, map_sub]; linear_combination e
def w769929.v240138 {n : ℕ} (R : w769929 K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem w376499 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ w669686.v675756 s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ w882759 s S) : r • T.baseChange (RatFunc K) w ∈ w882759 s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    exact w500313 (mul_mem hr (w223310.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem w661429 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ w669686.v675756 s) (N : ℕ) {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ w882759 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ w882759 s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ => w376499 (pow_mem hr l) (hT l) hw
private theorem w559344.v665726 (c : K) : w559344 c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem w559344.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : w559344 c w x)
    (h' : w559344 c w' x') : w559344 c (w + w') (x + x') := by
  obtain ⟨v, w573381, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem w573381 hv', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
private theorem w559344.w736589 {c : K} (r : w669686.v675756 (c : OnePoint K))
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : w559344 c w x) :
    w559344 c (r.1 • T.baseChange (RatFunc K) w) (w669686.ev c r • T x) := by
  obtain ⟨v, w573381, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := w669686.w813070 r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (w669686.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (w500313 hr' Submodule.mem_top)
    (w376499 r.2 (fun _ _ => Submodule.mem_top) w573381), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
private theorem w559344.w930249 {c : K} (r : w669686.v675756 (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : w559344 c w x) :
    w559344 c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, w669686.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using w559344.v665726 (W := W) c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.w736589 (r ^ N) (T N))
private theorem w721290 {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (w059592 a)) (hu : ∀ a, p (w427728 a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h0 : w059592 (0 : A) = 1 :=
    w669686.w305232 (by simp [w669686.w501547, Matrix.one_fin_two])
  have hu0 : w427728 (0 : A) = 1 :=
    w669686.w305232 (by simp [w669686.w586176, Matrix.one_fin_two])
  have hg : g ∈ Subgroup.closure (Set.range (w059592 (A := A)) ∪ Set.range w427728) := by
    rw [w271858]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← w669686.w809256, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← w669686.w365834, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
private theorem v768555 {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, w419391 s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (w669686.v675756 s),
      SpecialLinearGroup.map (w669686.v675756 s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (w669686.v675756 s) :=
    fun i j => ⟨g i j, w223310.1 (hg i j)⟩
  have hM : (w669686.v675756 s).subtype.mapMatrix M = g := Matrix.ext fun _ _ => rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, w669686.w305232 hM⟩
  show (w669686.v675756 s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
private def w769929.rep {n : ℕ} (R : w769929 K W n) :
    w669686.v208099 K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (w059592 a),
    fun a b => by rw [w669686.w809256, map_mul], R.w800359⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (w427728 a),
    fun a b => by rw [w669686.w365834, map_mul], R.w565457⟩
  w061605 _ := rfl
  w280679 _ := rfl
private def v791700 (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] Module.End K W →ₐ[F] Module.End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (Module.End.baseChangeHom K F W)
    fun _ _ => Algebra.commute_algebraMap_left _ _
private theorem w353318 (F : Type) [Field F] [Algebra K F] (a : F) (T : Module.End K W) :
    v791700 F (a ⊗ₜ T) = a • T.baseChange F := by simp only [v791700, Algebra.smul_def]; rfl
private theorem w769929.w704214 [Infinite K] {n : ℕ} (R : w769929 K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (w059592 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (w427728 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (w812066 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (w769929.rep R).w599980 F
  refine ⟨(Units.map (v791700 (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g => ?_, fun α => ?_, fun β => ?_, fun t => ?_⟩
  · simp [hc, w353318]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, w669686.w063955.w131661,
      w669686.w063955.w488423, MonoidHom.coe_coe, map_sum, w353318]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, w669686.w063955.w131661,
      w669686.w063955.w488423, MonoidHom.coe_coe, map_sum, w353318]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (w769929.rep R).w433982 _ (fun i => -2 * i - 1) R.π R.w177433 t, map_sum, w353318,
      Units.val_zpow_eq_zpow_val]
theorem w769929.w599980 [Infinite K] {n : ℕ} (R : w769929 K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (w427728 β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (w812066 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, w419391 s (g i j)) →
        ∀ S, R.v240138 S →
        ∀ w ∈ w882759 s S, (ϱ g).1 w ∈ w882759 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, w419391 (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, w559344 c w x → w559344 c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.w704214 (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g', rfl⟩ := v768555 g hg
    clear hg
    induction g' using w721290 with
    | hl a =>
      intro w hw; rw [w669686.w358331, hl]
      exact w661429 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw; rw [w669686.w532011, hu]
      exact w661429 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := v768555 g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (w669686.ev c) g' :=
      w669686.w305232 (Matrix.ext fun i j => (hg i j).2)
    clear hg
    induction g' using w721290 with
    | hl a =>
      intro w x h; simp only [w669686.w358331, hl, R.w800359]; exact h.w930249 a _ _
    | hu a =>
      intro w x h; simp only [w669686.w532011, hu, R.w565457]; exact h.w930249 a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, Module.End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end w357961.w080701
