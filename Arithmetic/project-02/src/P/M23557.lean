import P.M76460
import P.M51342

noncomputable section

open Submodule

namespace w439130.w893729.v024315.w802385

variable {K₀ : Type*} [Field K₀] (V₀ : ValuationSubring K₀)

theorem w792549 (K : Type*) [Field K] [Algebra K₀ K] :
    ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ := by
  obtain ⟨A, h, hA⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K₀ K).comp V₀.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) (fun x hx => ValuationSubring.mem_comap.2 (h ⟨x, hx⟩))⟩
  rw [ValuationSubring.mem_comap] at hx
  by_contra hx₀
  have hx0 : x ≠ 0 := fun e => hx₀ (e ▸ V₀.zero_mem)
  have hinv : x⁻¹ ∈ V₀ := (V₀.mem_or_inv_mem x).resolve_left hx₀
  have hu : IsUnit
      (((algebraMap K₀ K).comp V₀.subtype).codRestrict A.toSubring h ⟨x⁻¹, hinv⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap K₀ K x, hx⟩, Subtype.ext ?_⟩
    simp [hx0]
  obtain ⟨⟨y, hy⟩, hy'⟩ := isUnit_iff_exists_inv.1 (IsUnit.of_map _ _ hu)
  have h1 : x⁻¹ * y = 1 := congrArg Subtype.val hy'
  have hyx : y = x := by rw [← mul_inv_cancel_left₀ hx0 y, h1, mul_one]
  exact hx₀ (hyx ▸ hy)

theorem w738408 (k : K₀) (hk : k ∈ V₀) (e : K₀ × K₀) : k • e ∈ span V₀ {e} :=
  mem_span_singleton.2 ⟨⟨k, hk⟩, rfl⟩

theorem w177633 (a b : K₀ × K₀) (k : K₀) (hk : k ∈ V₀) :
    span V₀ {a} ⊔ span V₀ {b} = span V₀ {a} ⊔ span V₀ {b - k • a} := by
  apply le_antisymm
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    have := add_mem (mem_sup_right (mem_span_singleton_self (b - k • a)))
      (mem_sup_left (w738408 V₀ k hk a) : k • a ∈ span V₀ {a} ⊔ span V₀ {b - k • a})
    rwa [sub_add_cancel] at this
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    exact sub_mem (mem_sup_right (mem_span_singleton_self b))
      (mem_sup_left (w738408 V₀ k hk a))

theorem w495854 (x y : K₀ × K₀) (hx : x.2 = 0) (hy : y.2 = 0) :
    ∃ z : K₀ × K₀, z.2 = 0 ∧ span V₀ {x} ⊔ span V₀ {y} = span V₀ {z} := by
  by_cases h1 : x.1 = 0
  · have : x = 0 := Prod.ext h1 hx
    exact ⟨y, hy, by simp [this]⟩
  by_cases h : y.1 / x.1 ∈ V₀
  · refine ⟨x, hx, sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 ?_)⟩
    have : y = (y.1 / x.1) • x := Prod.ext (by simp [h1]) (by simp [hx, hy])
    rw [this]
    exact w738408 V₀ _ h x
  · have h' : x.1 / y.1 ∈ V₀ := by simpa [inv_div] using (V₀.mem_or_inv_mem _).resolve_left h
    have hy1 : y.1 ≠ 0 := fun e => h (by rw [e, zero_div]; exact V₀.zero_mem)
    refine ⟨y, hy, sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 ?_)⟩
    have : x = (x.1 / y.1) • y := Prod.ext (by simp [hy1]) (by simp [hx, hy])
    rw [this]
    exact w738408 V₀ _ h' y

theorem w177701 (a b : K₀ × K₀) : ∃ z w : K₀ × K₀, z.2 = 0 ∧ (w.2 = 0 → w = b) ∧
    span V₀ {a} ⊔ span V₀ {b} = span V₀ {z} ⊔ span V₀ {w} := by
  by_cases ha : a.2 = 0
  · exact ⟨a, b, ha, fun _ => rfl, rfl⟩
  by_cases hb : b.2 = 0
  · exact ⟨b, a, hb, fun h => absurd h ha, sup_comm _ _⟩
  by_cases h : b.2 / a.2 ∈ V₀
  · refine ⟨b - (b.2 / a.2) • a, a, by simp [ha], fun h' => absurd h' ha, ?_⟩
    rw [w177633 V₀ a b _ h, sup_comm]
  · have h' : a.2 / b.2 ∈ V₀ := by simpa [inv_div] using (V₀.mem_or_inv_mem _).resolve_left h
    refine ⟨a - (a.2 / b.2) • b, b, by simp [hb], fun _ => rfl, ?_⟩
    rw [sup_comm, w177633 V₀        b a _ h', sup_comm]

theorem w535585 (Ψ : Finset (K₀ × K₀)) :
    ∃ e₁ e₂ : K₀ × K₀, e₁.2 = 0 ∧ (e₂.2 = 0 → e₂ = 0) ∧
    span V₀ (Ψ : Set (K₀ × K₀)) = span V₀ {e₁} ⊔ span V₀ {e₂} := by
  classical
  induction Ψ using Finset.induction_on with
  | empty => exact ⟨0, 0, rfl, fun _ => rfl, by simp⟩
  | insert ψ Ψ _ ih =>
    obtain ⟨e₁, e₂, h₁, h₂, he⟩ := ih
    obtain ⟨z, w, hz, hw, hzw⟩ := w177701 V₀ ψ e₂
    obtain ⟨z', hz', w489167⟩ := w495854 V₀ e₁ z h₁ hz
    refine ⟨z', w, hz', fun h => (hw h).trans (h₂ (hw h ▸ h)), ?_⟩
    rw [Finset.coe_insert, span_insert, he, sup_left_comm, hzw, ← sup_assoc, w489167]

theorem w666821 {K : Type*} [Field K] [Algebra K₀ K] (V : ValuationSubring K) (c : K)
    (e₁ e₂ ω : K₀ × K₀) (b₁ b₂ : K₀) (hω : ω = b₁ • e₁ + b₂ • e₂) (w038838 : ω ≠ 0)
    (h₁ : algebraMap K₀ K b₁ / c ∈ V) (h₂ : algebraMap K₀ K b₂ / c ∈ V) :
    ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧
      c₀⁻¹ • ω ∈ span V₀ {e₁} ⊔ span V₀ {e₂} := by
  have key : ∀ k₁ k₂ : K₀, k₁ ∈ V₀ → k₂ ∈ V₀ →
      k₁ • e₁ + k₂ • e₂ ∈ span V₀ {e₁} ⊔ span V₀ {e₂} := fun k₁ k₂ hk₁ hk₂ =>
    add_mem (mem_sup_left (w738408 V₀ _ hk₁ _)) (mem_sup_right (w738408 V₀ _ hk₂ _))
  by_cases hb₁ : b₁ = 0
  · have hb₂ : b₂ ≠ 0 := by
      rintro rfl
      exact w038838 (by simp [hω, hb₁])
    refine ⟨b₂, hb₂, h₂, ?_⟩
    have : b₂⁻¹ • ω = (0 : K₀) • e₁ + (1 : K₀) • e₂ := by
      rw [hω, hb₁, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb₂, mul_zero]
    rw [this]
    exact key _ _ V₀.zero_mem V₀.one_mem
  by_cases h : b₂ / b₁ ∈ V₀
  · refine ⟨b₁, hb₁, h₁, ?_⟩
    have : b₁⁻¹ • ω = (1 : K₀) • e₁ + (b₂ / b₁) • e₂ := by
      rw [hω, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb₁, div_eq_inv_mul]
    rw [this]
    exact key _ _ V₀.one_mem h
  · have h' : b₁ / b₂ ∈ V₀ := by simpa [inv_div] using (V₀.mem_or_inv_mem _).resolve_left h
    have hb₂ : b₂ ≠ 0 := fun e => h (by rw [e, zero_div]; exact V₀.zero_mem)
    refine ⟨b₂, hb₂, h₂, ?_⟩
    have : b₂⁻¹ • ω = (b₁ / b₂) • e₁ + (1 : K₀) • e₂ := by
      rw [hω, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb₂, div_eq_inv_mul]
    rw [this]
    exact key _ _ h' V₀.one_mem

end w439130.w893729.v024315.w802385

namespace w439130.w893729.v024315

open w802385

theorem w523367 : w431506 := by
  intro K₀ K _ _ _ V₀
  obtain ⟨V, hV⟩ := w792549 V₀ K
  refine ⟨V, hV, fun Ψ ω c hω hc hmem => ?_⟩
  obtain ⟨e₁, e₂, h₁, h₂, he⟩ := w535585 V₀ Ψ
  have hf : ∀ k ∈ V₀, algebraMap K₀ K k ∈ V := fun k hk => by
    rw [← hV] at hk
    exact hk
  set F := Prod.map (algebraMap K₀ K) (algebraMap K₀ K) with hF
  have hle : span V (F '' (Ψ : Set (K₀ × K₀))) ≤ span V {F e₁} ⊔ span V {F e₂} := by
    rw [span_le]
    rintro _ ⟨ψ, hψ, rfl⟩
    have : ψ ∈ span V₀ (Ψ : Set (K₀ × K₀)) := subset_span hψ
    rw [he, mem_sup] at this
    obtain ⟨y, hy, z, hz, rfl⟩ := this
    obtain ⟨k₁, rfl⟩ := mem_span_singleton.1 hy
    obtain ⟨k₂, rfl⟩ := mem_span_singleton.1 hz
    have : F (k₁ • e₁ + k₂ • e₂) = (⟨_, hf _ k₁.2⟩ : V) • F e₁ + (⟨_, hf _ k₂.2⟩ : V) • F e₂ := by
      ext <;> simp [hF, Algebra.smul_def]
    rw [SetLike.mem_coe, this]
    exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  obtain ⟨_, hy, _, hz, hyz⟩ := mem_sup.1 (hle hmem)
  obtain ⟨a₁, rfl⟩ := mem_span_singleton.1 hy
  obtain ⟨a₂, rfl⟩ := mem_span_singleton.1 hz
  have w926895 := congrArg Prod.fst hyz
  have E2 := congrArg Prod.snd hyz
  simp [hF, h₁] at w926895 E2
  have w194244 : (a₁ : K) * algebraMap K₀ K e₁.1 + (a₂ : K) * algebraMap K₀ K e₂.1 =
      c⁻¹ * algebraMap K₀ K ω.1 := w926895
  have w311448 : (a₂ : K) * algebraMap K₀ K e₂.2 = c⁻¹ * algebraMap K₀ K ω.2 := E2
  clear w926895 E2 hyz hy hz hle hmem
  rw [he]
  suffices ∃ b₁ b₂ : K₀, ω = b₁ • e₁ + b₂ • e₂ ∧ algebraMap K₀ K b₁ / c ∈ V ∧
      algebraMap K₀ K b₂ / c ∈ V by
    obtain ⟨b₁, b₂, hb, hb₁, hb₂⟩ := this
    exact w666821 V₀ V c e₁ e₂ ω b₁ b₂ hb hω hb₁ hb₂
  by_cases hq : e₂.2 = 0
  · have he₂ : e₂ = 0 := h₂ hq
    have w310437 : ω.2 = 0 := by
      rw [hq, map_zero, mul_zero, eq_comm, mul_eq_zero] at w311448
      simpa [hc] using w311448
    rw [he₂] at w194244
    by_cases hr : e₁.1 = 0
    · refine absurd (Prod.ext ?_ w310437) hω
      rw [hr] at w194244
      simpa [hc] using w194244
    · refine ⟨ω.1 / e₁.1, 0, Prod.ext (by simp [he₂, hr]) (by simp [he₂, h₁, w310437]), ?_, by simp⟩
      have hr' : algebraMap K₀ K e₁.1 ≠ 0 := by simpa using hr
      have : (a₁ : K) = algebraMap K₀ K (ω.1 / e₁.1) / c := by
        simp only [Prod.fst_zero, map_zero, mul_zero, add_zero] at w194244
        rw [map_div₀]
        field_simp
        field_simp at w194244
        linear_combination w194244
      exact this ▸ a₁.2
  · have hq' : algebraMap K₀ K e₂.2 ≠ 0 := by simpa using hq
    have ha₂ : (a₂ : K) = algebraMap K₀ K (ω.2 / e₂.2) / c := by
      rw [map_div₀]
      field_simp
      field_simp at w311448
      linear_combination w311448
    by_cases hr : e₁.1 = 0
    · refine ⟨0, ω.2 / e₂.2, Prod.ext ?_ (by simp [hq]), by simp, ha₂ ▸ a₂.2⟩
      rw [hr, map_zero, mul_zero, zero_add, ha₂] at w194244
      simp only [zero_smul, zero_add, Prod.smul_fst, smul_eq_mul]
      apply (algebraMap K₀ K).injective
      rw [map_mul, map_div₀]
      rw [map_div₀] at w194244
      field_simp
      field_simp at w194244
      linear_combination -w194244
    · have hr' : algebraMap K₀ K e₁.1 ≠ 0 := by simpa using hr
      refine ⟨(ω.1 - ω.2 / e₂.2 * e₂.1) / e₁.1, ω.2 / e₂.2,
        Prod.ext (by simp [hr]) (by simp [h₁, hq]), ?_, ha₂ ▸ a₂.2⟩
      have : (a₁ : K) = algebraMap K₀ K ((ω.1 - ω.2 / e₂.2 * e₂.1) / e₁.1) / c := by
        rw [ha₂] at w194244
        simp only [map_div₀, map_sub, map_mul] at w194244 ⊢
        field_simp
        field_simp at w194244
        linear_combination w194244
      exact this ▸ a₁.2

end w439130.w893729.v024315
