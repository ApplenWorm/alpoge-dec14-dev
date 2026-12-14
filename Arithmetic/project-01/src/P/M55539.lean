import Mathlib
import P.M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w649762

open w733392.w556726 w733392.w556726.Z Module

noncomputable section

theorem w839775 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ v799669 J :=
  (Submodule.projectionOnto (v799669 J) V h x).2

theorem w403996 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    (x : Fin 4 → ℂ) : proj h x = 0 ↔ x ∈ V :=
  Submodule.projection_apply_eq_zero_iff h

theorem w711471 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    {x : Fin 4 → ℂ} (hx : x ∈ v799669 J) : proj h x = x :=
  Submodule.projection_apply_of_mem_left h hx

theorem w731356 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    (x : Fin 4 → ℂ) : x - proj h x ∈ V := by
  rw [← w403996 h, map_sub, w711471 h (w839775 h x), sub_self]

theorem w604747 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    {x y : Fin 4 → ℂ} (hy : y ∈ v799669 J) (hxy : x - y ∈ V) : proj h x = y := by
  have h1 : proj h x - y ∈ v799669 J := (v799669 J).sub_mem (w839775 h x) hy
  have h2 : proj h x - y ∈ V := by
    have := V.sub_mem hxy (w731356 h x)
    rwa [show x - y - (x - proj h x) = proj h x - y by abel] at this
  have h3 : proj h x - y = 0 := by
    have hd := h.disjoint
    rw [Submodule.disjoint_def] at hd
    exact hd _ h1 h2
  exact sub_eq_zero.mp h3

theorem w394898 (J : Finset (Fin 4)) : finrank ℂ (v799669 J) = J.card := by
  classical
  let f : v799669 J →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun v i => (v : Fin 4 → ℂ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ J
      · exact congrFun hvw ⟨i, hi⟩
      · rw [v.2 i hi, w.2 i hi]
    · intro g
      refine ⟨⟨fun i => if hi : i ∈ J then g ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩, ?_⟩
      funext i
      simp [f]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

theorem w796361 : v799669 (∅ : Finset (Fin 4)) = ⊥ := by
  ext v
  simp only [Submodule.mem_bot]
  constructor
  · intro w573381
    funext i
    exact w573381 i (Finset.notMem_empty i)
  · rintro rfl i _
    rfl

theorem w777993 (V : Submodule ℂ (Fin 4 → ℂ)) :
    ∃ J : Finset (Fin 4), IsCompl (v799669 J) V := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin 4))).filter fun J => Disjoint (v799669 J) V
  have hS : S.Nonempty := ⟨∅, by simp [S, w796361]⟩
  obtain ⟨J, w337794, w347069⟩ := Finset.exists_max_image S Finset.card hS
  have w513829 : Disjoint (v799669 J) V := (Finset.mem_filter.mp w337794).2
  refine ⟨J, w513829, ?_⟩
  rw [codisjoint_iff]
  by_contra w713276
  have : ∃ i : Fin 4, Pi.single i (1 : ℂ) ∉ v799669 J ⊔ V := by
    by_contra w264725
    simp only [not_exists, not_not] at w264725
    apply w713276
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (x i) (w264725 i)
    convert this using 1
    funext k
    by_cases hk : i = k
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  obtain ⟨i, hi⟩ := this
  have w028466 : i ∉ J := by
    intro w028466
    apply hi
    refine Submodule.mem_sup_left fun k hk => ?_
    have : k ≠ i := fun e => hk (e ▸ w028466)
    simp [this]
  have hdis : Disjoint (v799669 (insert i J)) V := by
    rw [Submodule.disjoint_def]
    intro x hx hxV
    have hy : x - x i • Pi.single i (1 : ℂ) ∈ v799669 J := by
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · have : k ∉ insert i J := by simp [hki, hk]
        simp [hx k this, hki]
    by_cases hxi : x i = 0
    · have : x ∈ v799669 J := by
        have := hy
        rwa [hxi, zero_smul, sub_zero] at this
      exact (Submodule.disjoint_def.mp w513829) x this hxV
    · exfalso
      apply hi
      have : Pi.single i (1 : ℂ) = (x i)⁻¹ • (-(x - x i • Pi.single i (1 : ℂ)) + x) := by
        rw [neg_sub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hxi, one_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.mem_sup_right hxV))
      exact Submodule.mem_sup_left ((v799669 J).neg_mem hy)
  have hmem : insert i J ∈ S := by simp [S, hdis]
  have := w347069 _ hmem
  rw [Finset.card_insert_of_notMem w028466] at this
  omega

theorem w949717 {l : ℂ} (Λ : v885827 l) : Function.Injective (Matrix.toLin' Λ.w309980) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h2 := congrFun hu 2
  have h3 := congrFun hu 3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, v885827.w309980, Fin.sum_univ_two] at h2 h3
  funext k
  fin_cases k
  · exact h2
  · exact h3

theorem w857708 {l : ℂ} (Λ : v885827 l) : finrank ℂ Λ.w925005 = 2 := by
  unfold v885827.w925005
  rw [LinearMap.finrank_range_of_inj (w949717 Λ)]
  simp

theorem w575875 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (v799669 J) V) (hWV : Λ.w925005 ≤ V) : sig Λ h = 0 := by
  unfold sig
  have : Λ.w925005.map (proj h) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨w, hw, rfl⟩
    exact (w403996 h w).mpr (hWV hw)
  rw [this, finrank_bot]

theorem w815583 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (v799669 J) V) (hWV : ¬ Λ.w925005 ≤ V) : 1 ≤ sig Λ h := by
  unfold sig
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hb
  apply hWV
  intro w hw
  rw [← w403996 h]
  have : proj h w ∈ Λ.w925005.map (proj h) := ⟨w, hw, rfl⟩
  rw [hb] at this
  exact this

theorem w260061 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (v799669 J) V) (hWV : Λ.w925005 ⊓ V = ⊥) : sig Λ h = 2 := by
  unfold sig
  have hr : Λ.w925005.map (proj h) = LinearMap.range (proj h ∘ₗ Λ.w925005.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hi : Function.Injective (proj h ∘ₗ Λ.w925005.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : Fin 4 → ℂ) ∈ V := (w403996 h w).mp hw
    have h2 : (w : Fin 4 → ℂ) ∈ Λ.w925005 ⊓ V := ⟨w.2, h1⟩
    rw [hWV, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  rw [hr, LinearMap.finrank_range_of_inj hi, w857708]

theorem w986759 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (v799669 J) V) (c R : ℕ) (w780043 : 1 ≤ c)
    (H : ∀ Γ : Finset (Fin 4 → ℂ), (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ') → Γ.card * c ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ m * c ≤ R ∧ ∀ la ∈ Λ.w156585, (m : ℂ) • proj h la ∈ w736387 Λ J := by
  classical
  let P : AddSubgroup (Fin 4 → ℂ) := Λ.w156585.map (proj h).toAddMonoidHom
  let Q : AddSubgroup P := (w736387 Λ J).addSubgroupOf P
  have hcard : ∀ s : Finset (P ⧸ Q), s.card * c ≤ R := by
    intro s
    let rep : P ⧸ Q → Fin 4 → ℂ := fun g => ((Quotient.out g : P) : Fin 4 → ℂ)
    have hinj : Function.Injective rep := by
      intro g g' hgg
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      have : ((Quotient.out g : P) : Fin 4 → ℂ) = ((Quotient.out g' : P) : Fin 4 → ℂ) := hgg
      have : -(Quotient.out g : P) + Quotient.out g' = 0 := by
        apply Subtype.ext
        simp [this]
      rw [this]
      exact Q.zero_mem
    have := H (s.image rep) ?_ ?_
    · rwa [Finset.card_image_of_injective _ hinj] at this
    · intro γ hγ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨la, hla, he⟩ := (Quotient.out g : P).2
      exact ⟨la, hla, he⟩
    · intro γ hγ γ' hγ' hd
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hγ'
      congr 1
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      show ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) ∈ w736387 Λ J
      have : ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) = -(rep g - rep g') := by
        simp [rep]; abel
      rw [this]
      exact (w736387 Λ J).neg_mem hd
  have h0 : (0 : Fin 4 → ℂ) ∈ w736387 Λ J := (w736387 Λ J).zero_mem
  have hc1 : c ≤ R := by
    have := H {0} (fun γ hγ => ⟨0, Λ.w156585.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    simpa using this
  have hc : c ≠ 0 := by omega
  have hfin : Finite (P ⧸ Q) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (P ⧸ Q) (R + 1)
    have := hcard s
    rw [hs] at this
    have : (R + 1) * 1 ≤ (R + 1) * c := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hc)
    omega
  have w539228 := Fintype.ofFinite (P ⧸ Q)
  refine ⟨Nat.card (P ⧸ Q), Nat.card_pos, ?_, fun la hla => ?_⟩
  · have := hcard Finset.univ
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  · have hx : proj h la ∈ P := ⟨la, hla, rfl⟩
    have hz : (Nat.card (P ⧸ Q) • (QuotientAddGroup.mk ⟨proj h la, hx⟩ : P ⧸ Q)) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
    have : ((Nat.card (P ⧸ Q) • (⟨proj h la, hx⟩ : P) : P) : Fin 4 → ℂ) ∈ w736387 Λ J := hz
    rw [AddSubgroup.coe_nsmul] at this
    rwa [Nat.cast_smul_eq_nsmul]

end

end w733392.w556726.w649762
