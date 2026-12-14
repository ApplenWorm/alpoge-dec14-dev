import P.M83699

namespace w439130.w906888
open scoped InnerProductSpace
open InnerProductSpace Submodule Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem w579249 {d : ℕ} (b : Fin (d + 1) → E) (hb : LinearIndependent ℝ b) (v : E)
    (w573381 : v ∈ span ℤ (Set.range b)) (hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m) :
    ∃ b' : Fin (d + 1) → E, LinearIndependent ℝ b' ∧ span ℤ (Set.range b') = span ℤ (Set.range b) ∧ b' 0 = v := by
  classical
  have w746082 : LinearIndependent ℤ b := hb.restrict_scalars' ℤ
  have w961853 : v ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hprim (1 / 2) (by simp)
    have h2 : (2 : ℝ) * m = 1 := by rw [← hm]; norm_num
    have h2' : (2 : ℤ) * m = 1 := by exact_mod_cast h2
    omega
  let w : span ℤ (Set.range b) := ⟨v, w573381⟩
  obtain ⟨n, bM, bN, f, a, snf⟩ := (span ℤ {w}).smithNormalForm (Basis.span w746082)
  have hn : n = 1 := by
    have hli : LinearIndependent ℤ (fun _ : Fin 1 => w) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      rw [Fin.sum_univ_one] at hg
      have hg' := congrArg Subtype.val hg
      rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, ZeroMemClass.coe_zero] at hg'
      exact_mod_cast (smul_eq_zero.mp hg').resolve_right w961853
    have h1 := finrank_span_eq_card hli
    rw [Set.range_const, Fintype.card_fin] at h1
    rw [← h1, finrank_eq_card_basis bN, Fintype.card_fin]
  subst hn
  set c := bN.repr ⟨w, mem_span_singleton_self w⟩ 0
  set j := f 0
  set u := c * a 0
  have hwu : w = u • bM j := by
    have hs := bN.sum_repr ⟨w, mem_span_singleton_self w⟩
    rw [Fin.sum_univ_one] at hs
    have hs' := congrArg Subtype.val hs
    rw [Submodule.coe_smul, snf, smul_smul] at hs'
    exact hs'.symm
  have hvu : v = (u : ℝ) • (bM j : E) := by
    have := congrArg Subtype.val hwu
    rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] at this
    exact this
  have hu0 : (u : ℝ) ≠ 0 := by
    rintro h
    exact w961853 (by rw [hvu, h, zero_smul])
  have hunit : IsUnit u := by
    obtain ⟨m, hm⟩ := hprim (u : ℝ)⁻¹ (by rw [hvu, smul_smul, inv_mul_cancel₀ hu0, one_smul]; exact (bM j).2)
    have h1 : (u : ℝ) * m = 1 := by rw [← hm, mul_inv_cancel₀ hu0]
    have w860464 : u * m = 1 := by exact_mod_cast h1
    exact ⟨⟨u, m, w860464, by rw [mul_comm]; exact w860464⟩, rfl⟩
  let b'' := (bM.reindex (Equiv.swap 0 j)).isUnitSMul (w := fun i => if i = 0 then u else 1)
    (fun i => by by_cases h : i = 0 <;> simp [h, hunit])
  have w477261 : span ℤ (Set.range fun i => (b'' i : E)) = span ℤ (Set.range b) := by
    rw [Set.range_comp' Subtype.val b'',
      show Subtype.val '' Set.range b'' = (span ℤ (Set.range b)).subtype '' Set.range b'' from rfl,
      Submodule.span_image, b''.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun i => (b'' i : E), ?_, ?_, ?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, w477261,
      span_span_of_tower, finrank_span_eq_card hb]
  · exact w477261
  · simp only [b'', Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      ↓reduceIte]
    rw [hvu, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]

end w439130.w906888
