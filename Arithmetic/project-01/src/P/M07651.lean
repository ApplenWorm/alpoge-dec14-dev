import P.M82975

noncomputable section

open Module

namespace w341306

lemma w811975.v379014 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : V) (hu : 0 < ‖u‖) :
    ∃ t : V →ₗ[ℝ] ℝ, t u = 1 ∧ ∀ w, |t w| * ‖u‖ ≤ ‖w‖ := by
  refine ⟨(‖u‖ ^ 2)⁻¹ • (innerSL ℝ u).toLinearMap, ?_, fun w => ?_⟩
  · show (‖u‖ ^ 2)⁻¹ * inner ℝ u u = 1
    rw [real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (by positivity)
  · show |(‖u‖ ^ 2)⁻¹ * inner ℝ u w| * ‖u‖ ≤ ‖w‖
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (‖u‖ ^ 2)⁻¹ * (‖u‖ * ‖w‖) * ‖u‖ := by
          gcongr
          exact abs_real_inner_le_norm u w
      _ = ‖w‖ := by field_simp

lemma w811975.w589363 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : M →+ V)
    (h1 : ∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) (a : ℤ) (x : M) (h : a • x = 0) (hx : x ≠ 0) : a = 0 := by
  have h2 : (a : ℝ) • Q x = 0 := by rw [Int.cast_smul_eq_zsmul, ← map_zsmul, h, map_zero]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · have h4 := h1 x hx
    rw [h3, norm_zero] at h4
    linarith

lemma w811975.v576431 {M : Type} [Zero M] (f : M → ℝ) (h1 : ∀ x, x ≠ 0 → 1 ≤ f x) (h : ∃ x : M, x ≠ 0) :
    ∃ x, x ≠ 0 ∧ ∀ y, y ≠ 0 → f x ≤ 3 / 2 * f y := by
  have hn : (f '' {x | x ≠ 0}).Nonempty := Set.Nonempty.image f h
  have hl : ∀ s ∈ f '' {x | x ≠ 0}, 1 ≤ s := by
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  have h2 := le_csInf hn hl
  obtain ⟨_, ⟨x, hx, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hn (show sInf (f '' {x | x ≠ 0}) <
    3 / 2 * sInf (f '' {x | x ≠ 0}) by linarith)
  refine ⟨x, hx, fun y hy => ?_⟩
  have h4 := csInf_le ⟨1, hl⟩ (Set.mem_image_of_mem f (show y ∈ {x | x ≠ 0} from hy))
  linarith

lemma w811975.v687809 {M V : Type} [AddCommGroup M] [AddCommGroup V] (x : M) (P : M →+ V) (hP : P x = 0) :
    ∃ (M' : Type) (_ : AddCommGroup M') (π : M →+ M') (Q' : M' →+ V), Function.Surjective π ∧
      (∀ y, π y = 0 ↔ ∃ k : ℤ, k • x = y) ∧ ∀ y, Q' (π y) = P y := by
  refine ⟨M ⧸ AddSubgroup.zmultiples x, inferInstance, QuotientAddGroup.mk' _, QuotientAddGroup.lift _ P ?_,
    QuotientAddGroup.mk'_surjective _, fun y => ?_, fun _ => rfl⟩
  · intro y hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    show P (k • x) = 0
    rw [map_zsmul, hP, smul_zero]
  · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]

lemma w811975.v301926 {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module.Finite ℤ M] (x : M) (π : M →+ M')
    (hs : Function.Surjective π) (hk : ∀ y, π y = 0 ↔ ∃ k : ℤ, k • x = y) (hx : ∀ a : ℤ, a • x = 0 → a = 0) :
    finrank ℤ M' + 1 = finrank ℤ M := by
  have h1 := (π.toIntLinearMap.quotKerEquivOfSurjective hs).finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker π.toIntLinearMap)
  have h3 : LinearMap.ker π.toIntLinearMap = Submodule.span ℤ (Set.range fun _ : Unit => x) := by
    ext y
    rw [Set.range_const, Submodule.mem_span_singleton, LinearMap.mem_ker]
    exact hk y
  have h4 : finrank ℤ (LinearMap.ker π.toIntLinearMap) = 1 := by
    rw [h3, finrank_span_eq_card, Fintype.card_unit]
    refine Fintype.linearIndependent_iff.2 fun g hg i => hx _ ?_
    simpa using hg
  rw [← h1, ← h2, h4]

lemma w811975.v044035 (m : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (M V : Type) [AddCommGroup M] [Module.Finite ℤ M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) → ∃ v : Fin m → M,
      (∀ x, ∃ a : Fin m → ℤ, ∑ i, a i • v i = x) ∧ ∀ (a : Fin m → ℤ) j, |(a j : ℝ)| ≤ c * ‖Q (∑ i, a i • v i)‖ := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun M V _ _ _ _ Q hr h1 => ⟨Fin.elim0, fun x => ⟨Fin.elim0, ?_⟩, fun a j => j.elim0⟩⟩
    obtain ⟨a, ha, hx⟩ := Module.finrank_eq_zero_iff.1 hr x
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    by_contra h
    exact ha (w811975.w589363 Q h1 a x hx (Ne.symm h))
  | succ m ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨1 + 12 * c + 6 * m * c, by positivity, fun M V _ _ _ _ Q hr h1 => ?_⟩
    have w713276 : ∃ x : M, x ≠ 0 := by
      by_contra h
      have h0 : finrank ℤ M = 0 := Module.finrank_eq_zero_iff.2 fun x =>
        ⟨1, one_ne_zero, by rw [one_smul]; exact not_not.1 fun hx => h ⟨x, hx⟩⟩
      omega
    obtain ⟨x, hx, w159613⟩ := w811975.v576431 (fun y => ‖Q y‖) h1 w713276
    have hu := h1 x hx
    obtain ⟨t, w038255, ht⟩ := w811975.v379014 (Q x) (by linarith)
    obtain ⟨P, hP⟩ : ∃ P : M →+ V, ∀ y, P y = (6 : ℝ) • (Q y - t (Q y) • Q x) :=
      ⟨AddMonoidHom.mk' (fun y => (6 : ℝ) • (Q y - t (Q y) • Q x)) fun y z => by
        simp only [map_add]
        module, fun _ => rfl⟩
    have hN : ∀ y, ‖P y‖ = 6 * ‖Q y - t (Q y) • Q x‖ := fun y => by
      rw [hP, norm_smul, Real.norm_of_nonneg (by norm_num)]
    obtain ⟨M', _, π, Q', hs, hk, hQ⟩ := w811975.v687809 x P (by rw [hP, w038255, one_smul, sub_self, smul_zero])
    have : Module.Finite ℤ M' := Module.Finite.of_surjective π.toIntLinearMap hs
    have hr' := w811975.v301926 x π hs hk fun a ha => w811975.w589363 Q h1 a x ha hx
    have hlift : ∀ y', ∃ w, π w = y' ∧ |t (Q w)| ≤ 1 / 2 := fun y' => by
      obtain ⟨y, rfl⟩ := hs y'
      refine ⟨y - round (t (Q y)) • x, ?_, ?_⟩
      · rw [map_sub, (hk _).2 ⟨_, rfl⟩, sub_zero]
      · simp only [map_sub, map_zsmul, w038255, zsmul_eq_mul, mul_one]
        exact abs_sub_round _
    have w860464 : ∀ y', y' ≠ 0 → 1 ≤ ‖Q' y'‖ := fun y' hy => by
      obtain ⟨w, rfl, hw⟩ := hlift y'
      have h2 : ‖Q x‖ ≤ 3 / 2 * ‖Q w‖ := w159613 w fun h => hy (by rw [h, map_zero])
      have h3 := norm_add_le (Q w - t (Q w) • Q x) (t (Q w) • Q x)
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h3
      have h4 := mul_le_mul_of_nonneg_right hw (norm_nonneg (Q x))
      rw [hQ, hN]
      linarith
    have hle : ∀ y, ‖Q' (π y)‖ ≤ 12 * ‖Q y‖ := fun y => by
      have h3 := norm_sub_le (Q y) (t (Q y) • Q x)
      rw [norm_smul, Real.norm_eq_abs] at h3
      rw [hQ, hN]
      linarith [ht (Q y)]
    obtain ⟨v, w573381, hb⟩ := ih M' V Q' (by omega) w860464
    choose w hw hw' using fun i => hlift (v i)
    have hπ : ∀ a : Fin m → ℤ, π (∑ i, a i • w i) = ∑ i, a i • v i := fun a => by
      simp only [map_sum, map_zsmul, hw]
    refine ⟨Fin.cons x w, fun y => ?_, fun a j => ?_⟩
    · obtain ⟨a, ha⟩ := w573381 (π y)
      obtain ⟨k, hk'⟩ := (hk (y - ∑ i, a i • w i)).1 (by rw [map_sub, hπ, ha, sub_self])
      refine ⟨Fin.cons k a, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hk', sub_add_cancel]
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      generalize hy : a 0 • x + ∑ i, a (Fin.succ i) • w i = y
      have h0 := norm_nonneg (Q y)
      have w924030 := mul_nonneg hc h0
      have h2 : ∀ i, |(a (Fin.succ i) : ℝ)| ≤ 12 * (c * ‖Q y‖) := fun i => by
        have h3 := hb (fun i => a (Fin.succ i)) i
        have h4 : π y = ∑ i, a (Fin.succ i) • v i := by
          rw [← hy, map_add, (hk _).2 ⟨_, rfl⟩, zero_add, hπ]
        rw [← h4] at h3
        linarith [mul_le_mul_of_nonneg_left (hle y) hc]
      refine Fin.cases ?_ (fun i => ?_) j
      · have h3 : (a 0 : ℝ) = t (Q y) - ∑ i, (a (Fin.succ i) : ℝ) * t (Q (w i)) := by
          simp only [← hy, map_add, map_sum, map_zsmul, w038255, zsmul_eq_mul, mul_one, add_sub_cancel_right]
        have h4 : |∑ i, (a (Fin.succ i) : ℝ) * t (Q (w i))| ≤ m * (6 * (c * ‖Q y‖)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have h5 := Finset.sum_le_card_nsmul Finset.univ (fun i => |(a (Fin.succ i) : ℝ) * t (Q (w i))|)
            (6 * (c * ‖Q y‖)) fun i _ => by
              rw [abs_mul]
              linarith [mul_le_mul (h2 i) (hw' i) (abs_nonneg _) (by positivity)]
          simpa using h5
        have h5 : |t (Q y)| ≤ ‖Q y‖ := le_trans (le_mul_of_one_le_right (abs_nonneg _) hu) (ht _)
        have w911673 := abs_sub (t (Q y)) (∑ i, (a (Fin.succ i) : ℝ) * t (Q (w i)))
        rw [h3]
        linarith
      · have h3 : 0 ≤ (m : ℝ) * (c * ‖Q y‖) := by positivity
        linarith [h2 i]

lemma w811975.v469795 {M : Type} [AddCommGroup M] {m : ℕ} (f : M → ℝ) (hf : f 0 = 0) (v : Fin m → M)
    (w573381 : ∀ x, ∃ a : Fin m → ℤ, ∑ i, a i • v i = x) (hb : ∀ (a : Fin m → ℤ) j, |(a j : ℝ)| ≤ f (∑ i, a i • v i)) :
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ f x := by
  have li : LinearIndependent ℤ v := Fintype.linearIndependent_iff.2 fun a ha j => by
    have h1 := hb a j
    rw [ha, hf, abs_nonpos_iff] at h1
    exact_mod_cast h1
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := fun x _ =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).2 (w573381 x)
  refine ⟨Basis.mk li sp, fun x j => ?_⟩
  have h1 := (Basis.mk li sp).sum_repr x
  simp only [Basis.mk_apply] at h1
  have h2 := hb ((Basis.mk li sp).repr x) j
  rwa [h1] at h2

theorem w111831 : v354052 := fun m => by
  obtain ⟨c, -, h⟩ := w811975.v044035 m
  refine ⟨c, fun M V _ _ _ _ _ Q hr h1 => ?_⟩
  obtain ⟨v, w573381, hb⟩ := h M V Q hr h1
  exact w811975.v469795 (fun x => c * ‖Q x‖) (by simp) v w573381 hb

end w341306
