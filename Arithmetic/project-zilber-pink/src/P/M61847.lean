import P.M88753

set_option autoImplicit false
noncomputable section
namespace w228282.w919769
open Set

theorem w984474 (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev v104270 (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem w571802 {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (v104270 K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [w984474, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem w532189 {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem w559555 (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem w910465 (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (v104270 K).eRk (S ∪ T) = (v104270 K).eRk S + (v104270 (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (v104270 K).closure (S ∪ T) ↔ e ∈ (v104270 (K ⊔ Subfield.closure S)).closure T := by
      rw [w571802, w571802, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (v104270 K).closure (S ∪ T)
    · rw [w559555 _ h, w559555 _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem w884059 {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (v104270 L).eRk T ≤ (v104270 K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (v104270 K).closure T
    · rwa [w559555 _ h, w559555 _ (w571802.2 (w532189 (sup_le_sup_right hL _) (w571802.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem w106771 {K : Subfield ℂ} {T : Set ℂ} : (v104270 K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [w571802, Subfield.closure_empty, sup_bot_eq]

theorem w671609 {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (v104270 K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def w022064 {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem w937951 (x : κ → ℂ) : (w022064 x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem w689706 {c₀ : κ} (h : x c₀ ≠ 0) : (v104270 K).eRk (w022064 x) = (v104270 K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((v104270 K).eRk_mono ?_).trans_eq ((v104270 K).eRk_closure_eq _))
    ((v104270 K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [w571802, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem w545415 (hx : x ≠ 0) : (v857391 K x : ℕ∞) = (v104270 K).eRk (w022064 x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((v104270 K).eRk_le_encard _).trans_lt (w937951 x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (w671609 K (fun c => x c / x c₀) N).1 (hN.trans (w689706 K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((w671609 K (fun a => x a / x c) n).2 hj).trans
    ((v104270 K).eRk_mono (show _ ⊆ w022064 x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem w741479 : w771037 := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← w671609 K fun c => x c / x c₀, ← w689706 K h, ← w545415 K hx, Nat.cast_le]
  · simp only [Nat.cast_add, w545415 _ hx, w545415 _ hy]
    exact (w910465 K _ (w937951 y)).symm.trans (union_comm _ _ ▸ w910465 K _ (w937951 x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), w545415 _ hy, w106771]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : v857391 L x ≤ v857391 K x := Nat.cast_le.1 ((w545415 L hx).trans_le ((w884059 hL (w937951 x)).trans_eq (w545415 K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((w545415 K hx).trans_le (le_trans ?_ (w545415 L hx).ge)))⟩
    have e := w910465 K L (w937951 x)
    rw [w106771.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((v104270 K).eRk_mono subset_union_right).trans_eq e

end w228282.w919769
