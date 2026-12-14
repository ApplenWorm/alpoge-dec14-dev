import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w648632
open IntermediateField Set
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K]

theorem w443571 {U U' : Set K} {c : K} (c0 : c ≠ 0) (h : ∀ g ∈ U, c * g ∈ U')
    (a : adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤) : adjoin k {a | ∃ g ∈ U', ∃ g' ∈ U', a = g / g'} = ⊤ :=
  top_unique (a.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨g, p, g', q, rfl⟩
    exact ⟨_, h g p, _, h g' q, (mul_div_mul_left _ _ c0).symm⟩)))

theorem w972899 {E : Type} [Field E] [Algebra E K] (B : IntermediateField k K) (hE : ∀ c, algebraMap E K c ∈ B) {U : Set K} {h : K}
    (hU : ∀ u ∈ U, u / h ∈ B) {y : K} (hy : y ∈ Submodule.span E U) : y / h ∈ B := by
  induction hy using Submodule.span_induction with
  | mem x m => exact hU x m
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ a b => rw [add_div]; exact add_mem a b
  | smul c x _ a => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (hE c) a

theorem v578396 {c m w : ℕ} (m0 : 0 < m) (h : c * m + 1 + m + m * (c * m + 1) ≤ w) :
    ∃ a b, w = c * m + 1 + m + (a * m + b * (c * m + 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans h)
  have q : c * m + 1 ≤ r / m := (Nat.le_div_iff_mul_le m0).2 ((mul_comm _ _).trans_le (Nat.le_of_add_le_add_left h))
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_left c (Nat.mod_lt r m0).le).trans ((Nat.le_succ _).trans q))
  refine ⟨a, r % m, congrArg _ ?_⟩
  have e := Nat.div_add_mod r m
  rw [ha] at e
  linarith

theorem w865349 (R : ℕ → Submodule k K) (one : 1 ∈ R 0) (mul : ∀ a b, R a * R b ≤ R (a + b)) (z : σ → K) {c m w : ℕ} (m0 : 0 < m)
    {g : K} (w586492 : g ≠ 0) (hg : g ∈ R m) (hz : ∀ i, z i * g ∈ R m)
    (sp : Submodule.span (adjoin k (range z)) (R (c * m + 1) : Set K) = ⊤) (hw : c * m + 1 + m + m * (c * m + 1) ≤ w) :
    adjoin k {a | ∃ g ∈ (R w : Set K), ∃ g' ∈ (R w : Set K), a = g / g'} = ⊤ := by
  obtain ⟨a, b, rfl⟩ := v578396 m0 hw
  have mm : ∀ {a b x y}, x ∈ R a → y ∈ R b → x * y ∈ R (a + b) := fun p q => mul _ _ (Submodule.mul_mem_mul p q)
  have w857491 : ∀ {a x}, x ∈ R a → ∀ i, x ^ i ∈ R (i * a) := fun p i => by
    induction i with
    | zero => rwa [pow_zero, zero_mul]
    | succ i ih => rw [pow_succ, Nat.succ_mul]; exact mm ih p
  obtain ⟨h, hh, h0⟩ : ∃ h ∈ R (c * m + 1), h ≠ 0 := by
    by_contra! n
    exact top_ne_bot (sp.symm.trans (Submodule.span_eq_bot.2 n))
  have t := mm (w857491 hg a) (w857491 hh b)
  have t0 := mul_ne_zero (pow_ne_zero a w586492) (pow_ne_zero b h0)
  refine top_unique fun x _ => ?_
  rw [← mul_div_cancel_right₀ x h0]
  refine w972899 _ (fun e => adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_) e.2) (fun u hu => ?_) (sp.ge Submodule.mem_top)
  · exact subset_adjoin _ _ ⟨_, mm (mm hh (hz i)) t, _, mm (mm hh hg) t, by field_simp⟩
  · exact subset_adjoin _ _ ⟨_, mm (mm hu hg) t, _, mm (mm hh hg) t, by field_simp⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)

omit [Algebra k F] [IsScalarTower k F L] in
theorem w395834 (r : L) (hr : r ∈ Algebra.adjoin F (range j)) : r ∈ Submodule.span F (range j) := by
  induction hr using Algebra.adjoin_induction with
  | mem x h => exact Submodule.subset_span h
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one _⟩)
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b =>
    have m := Submodule.mul_mem_mul a b
    rw [Submodule.span_mul_span] at m
    refine Submodule.span_mono ?_ m
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u * v, map_mul _ _ _⟩

theorem up (top : adjoin F (range j) = ⊤) {U : Set K} (a : adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤) :
    adjoin F {a | ∃ g ∈ (Submodule.span F (j '' U) : Set L), ∃ g' ∈ (Submodule.span F (j '' U) : Set L), a = g / g'} = ⊤ := by
  refine top_unique (top.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x => ?_)))
  have le : (adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}).map j ≤ (adjoin F {a | ∃ g ∈ (Submodule.span F (j '' U) : Set L),
      ∃ g' ∈ (Submodule.span F (j '' U) : Set L), a = g / g'}).restrictScalars k := by
    rw [adjoin_map]
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨_, ⟨g, p, g', q, rfl⟩, rfl⟩
    exact subset_adjoin F _ ⟨_, Submodule.subset_span ⟨g, p, rfl⟩, _, Submodule.subset_span ⟨g', q, rfl⟩, map_div₀ _ _ _⟩
  exact le ⟨x, a.ge mem_top, rfl⟩

variable (hl : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ))
include hl

theorem ext (T : K →ₗ[k] K) : ∃ Φ : L →ₗ[F] L, ∀ x, Φ (j x) = j (T x) := by
  let b := Module.Basis.ofVectorSpace k K
  have li := hl _ _ b.linearIndependent
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr F fun i => j (T (b i)))
  refine ⟨Φ, LinearMap.congr_fun (b.ext (f₁ := Φ.restrictScalars k ∘ₗ j.toLinearMap) (f₂ := j.toLinearMap ∘ₗ T) fun i => ?_)⟩
  have e := LinearMap.congr_fun hΦ (Module.Basis.span li i)
  rw [Module.Basis.constr_basis] at e
  simpa using e

theorem v034729 (E : IntermediateField k K) (top : adjoin F (range (j.comp E.val)) = ⊤) : E = ⊤ := by
  refine top_unique fun a _ => by_contra fun n => ?_
  obtain ⟨π, p1, p2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (x := a) (p := Submodule.span E {(1 : K)}) (fun m => by
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 m
    rw [← Algebra.algebraMap_eq_smul_one] at n
    exact n e.2) inferInstance
  have w042049 : π 1 = 0 := p2.le ⟨1, Submodule.subset_span rfl, rfl⟩
  obtain ⟨Φ, hΦ⟩ := ext j hl ((Algebra.linearMap E K ∘ₗ π).restrictScalars k)
  have key : ∀ y : K, ∀ r ∈ Algebra.adjoin F (range (j.comp E.val)), Φ (r * j y) = r * j (π y) := fun y r hr =>
    LinearMap.eqOn_span (f := Φ ∘ₗ LinearMap.mulRight F (j y)) (g := LinearMap.mulRight F (j (π y))) (by
      rintro _ ⟨e, rfl⟩
      change Φ (j e * j y) = j e * j (π y)
      rw [← map_mul, ← map_mul, hΦ]
      exact congrArg (fun t : E => j t) (π.map_smul e y)) (w395834 _ r hr)
  obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 (top.ge (mem_top (x := j a)))
  have s0 : s ≠ 0 := fun z => n (by
    rw [z, div_zero, map_eq_zero] at e
    exact e ▸ zero_mem _)
  have u := key a s hs
  have v := key 1 r hr
  rw [e, mul_div_cancel₀ _ s0] at u
  rw [map_one, mul_one, w042049, ZeroMemClass.coe_zero, map_zero, mul_zero, u] at v
  exact p1 (Subtype.ext ((map_eq_zero j).1 ((mul_eq_zero.1 v).resolve_left s0)))

theorem v105279 {U : Set K} (a : adjoin F {a | ∃ g ∈ (Submodule.span F (j '' U) : Set L),
    ∃ g' ∈ (Submodule.span F (j '' U) : Set L), a = g / g'} = ⊤) : adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤ := by
  obtain ⟨h, h0, hh⟩ : ∃ h ≠ (0 : K), ∀ u ∈ U, u / h ∈ adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} := by
    by_cases c : ∃ h ∈ U, h ≠ 0
    · obtain ⟨h, m, h0⟩ := c
      exact ⟨h, h0, fun u hu => subset_adjoin _ _ ⟨u, hu, h, m, rfl⟩⟩
    · refine ⟨1, one_ne_zero, fun u hu => ?_⟩
      rw [by_contra fun u0 => c ⟨u, hu, u0⟩, zero_div]
      exact zero_mem _
  refine v034729 j hl _ (top_unique (a.ge.trans (adjoin_le_iff.2 ?_)))
  rintro _ ⟨g, p, g', q, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 h0)]
  have w : ∀ y ∈ Submodule.span F (j '' U), y / j h ∈
      adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}).val)) := fun y hy => by
    refine w972899 _ (IntermediateField.algebraMap_mem _) (forall_mem_image.2 fun u hu => ?_) hy
    exact subset_adjoin _ _ ⟨⟨_, hh u hu⟩, map_div₀ j _ _⟩
  exact div_mem (w g p) (w g' q)

end w803620.w648632
