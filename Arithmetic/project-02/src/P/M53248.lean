import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def v981836 (x : F) : (w877358 k F → F) →ₗ[k] (w877358 k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem v660356 (x : F) (α : w877358 k F → F) :
    v981836 x α = fun P => x * α P := rfl

private theorem w672526 [w030724 k F] (hM : w458836) (w512847 : w660009) (x : F)
    {α : w877358 k F → F} (hα : α ∈ w165370 k F) : v981836 x α ∈ w165370 k F := by
  by_cases hx : x = 0
  · have h0 : v981836 x α = 0 := by funext P; simp [v660356, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : w165370 k F ≤ (w165370 k F).comap (v981836 x) := by
    unfold w165370
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : w877358 k F | ¬ P.v494659 0 (x * β P)}.Finite
    have hβ' : {P : w877358 k F | ¬ P.v494659 0 (β P)}.Finite := hβ
    refine ((w512847 k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.v494659 0 x := Or.inr (by omega)
    simpa using P.w058150 hM hx0 h.2
  exact hle hα

private theorem w024119 [w030724 k F] (hM : w458836) {x : F} {D E : v211053 k F}
    (hx : ∀ P : w877358 k F, P.v494659 (-(D P)) x) {α : w877358 k F → F} (hα : α ∈ w119155 E) :
    v981836 x α ∈ w119155 (D + E) := by
  have hle : w119155 E ≤ (w119155 (D + E)).comap (v981836 x) := by
    unfold w119155
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.v494659 (-(E P)) (β P) := hβ P
    refine P.w826404 ?_ (P.w058150 hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem w200678 (x : F) {α : w877358 k F → F} (hα : α ∈ v930599 k F) :
    v981836 x α ∈ v930599 k F := by
  simp only [v930599, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [v660356]⟩

private theorem w751857 [w030724 k F] (hM : w458836) {x : F} {D E : v211053 k F}
    (hx : ∀ P : w877358 k F, P.v494659 (-(D P)) x) {α : w877358 k F → F} (hα : α ∈ w119155 E ⊔ v930599 k F) :
    v981836 x α ∈ w119155 (D + E) ⊔ v930599 k F := by
  have hle : w119155 E ⊔ v930599 k F ≤ (w119155 (D + E) ⊔ v930599 k F).comap (v981836 x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (w024119 hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (w200678 x hβ))
  exact hle hα

private noncomputable def v137121 [w030724 k F] (hI : w312677) (hM : w458836)
    (lam : (w877358 k F → F) →ₗ[k] k) (E B : v211053 k F)
    (w605702 : ∀ α ∈ w119155 E ⊔ v930599 k F, lam α = 0) :
    w169090 k (E + B) →ₗ[k] Module.Dual k (w377109 k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ v981836 (x : F) ∘ₗ (w165370 k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := w751857 hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact w605702 _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, v660356]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, v660356, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem w584043 [w030724 k F] (hI : w312677) (hM : w458836)
    (lam : (w877358 k F → F) →ₗ[k] k) (E B : v211053 k F)
    (w605702 : ∀ α ∈ w119155 E ⊔ v930599 k F, lam α = 0) (x : w169090 k (E + B)) (β : w165370 k F) :
    v137121 hI hM lam E B w605702 x (Submodule.Quotient.mk β) = lam (v981836 (x : F) β) := rfl

private theorem w753638 [w030724 k F] (hI : w312677) (hM : w458836) (w512847 : w660009)
    (lam : (w877358 k F → F) →ₗ[k] k) (E B : v211053 k F)
    (w605702 : ∀ α ∈ w119155 E ⊔ v930599 k F, lam α = 0) (w713276 : ∃ α ∈ w165370 k F, lam α ≠ 0) :
    Function.Injective (v137121 hI hM lam E B w605702) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, w317182⟩ := w713276
  apply w317182
  have hβ : v981836 (x : F)⁻¹ α ∈ w165370 k F := w672526 hM w512847 _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [w584043, LinearMap.zero_apply] at h
  simpa [v660356, mul_inv_cancel_left₀ hx0] using h

private theorem w161502 [w030724 k F] (hI : w312677) (w512847 : w660009) (hD : w465028)
    {B : v211053 k F} (hB : 0 < B.v957260) : w169090 k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : w877358 k F, B P ≤ v964276 k f P := by
    intro P
    rw [v432712 w512847 h0]
    have h := (P.w428718 h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (v964276 k f - B).v957260 := by
    unfold v211053.v957260
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [v211053.w670036, hD k F f h0] at hnn
  omega

theorem w320412 : w677489 := by
  intro w181890 _ _ hI hD w512847 hM _ _ _ k F _ _ _ _ lam mu E E' w605702 w952903 w713276
  by_cases w365311 : ∀ α ∈ w165370 k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : w877358 k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [w365311 α hα, h0, map_zero]
  push Not at w365311
  have hP : Nonempty (w877358 k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := w713276
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := w181890 k F
  set n : ℕ := (3 * γ - E.v957260 - E'.v957260).toNat + 1 with hn
  have hn' : 3 * γ - E.v957260 - E'.v957260 ≤ ((3 * γ - E.v957260 - E'.v957260).toNat : ℤ) := Int.self_le_toNat _
  set B : v211053 k F := Finsupp.single (Classical.arbitrary (w877358 k F)) (n : ℤ) with w332491
  have w327331 : B.v957260 = n := by
    unfold v211053.v957260
    rw [w332491, Finsupp.sum_single_index rfl]
  have w204739 : w169090 k (-B) = ⊥ := w161502 hI w512847 hD (by rw [w327331]; omega)
  have : FiniteDimensional k (w377109 k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (w377109 k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [w204739, finrank_bot, v211053.w354840, w327331] at h
    unfold w249839 at h
    push_cast at h
    omega
  have h1 : E.v957260 + n + 1 - γ ≤ (Module.finrank k (w169090 k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [v211053.w763942, w327331] at h
    have : (0 : ℤ) ≤ w249839 k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.v957260 + n + 1 - γ ≤ (Module.finrank k (w169090 k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [v211053.w763942, w327331] at h
    have : (0 : ℤ) ≤ w249839 k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := w753638 hI hM w512847 lam E B w605702 w713276
  have w264240 := w753638 hI hM w512847 mu E' B w952903 w365311
  set s := LinearMap.range (v137121 hI hM lam E B w605702)
  set t := LinearMap.range (v137121 hI hM mu E' B w952903)
  have hs : Module.finrank k s = Module.finrank k (w169090 k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (w169090 k (E' + B)) :=
    LinearMap.finrank_range_of_inj w264240
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (w377109 k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (w169090 k (E + B)) + Module.finrank k (w169090 k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have w309750 : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (w377109 k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, w573381, w961853⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp w573381
  have w561916 : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact w961853 hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : v981836 (x₂ : F)⁻¹ α ∈ w165370 k F := w672526 hM w512847 _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [w584043, w584043] at h
  have e1 : v981836 (x₂ : F) (v981836 (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [v660356, mul_inv_cancel_left₀ w561916]
  have e2 : v981836 (x₁ : F) (v981836 (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [v660356]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end w439130.w902588
