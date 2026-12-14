module
public import P.M35499
public import P.M71879

@[expose] public section

open w387988 UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace w461327.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : w892617 p}

theorem w174582 {h : w892617 p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : w536022 φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [w536605, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem w304481 {P Q Q' : w196953} {σ σ' : ℂ ≃+* ℂ} {M M' : w892617 p} {X X' : w935529} (cm : w192991 P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : w106374 p P.τ) (r : v667774 σ P Q p M) (r' : v667774 σ' P Q' p M') (a : v785893 X) (a' : v785893 X')
    (b : w891620 X P.τ Q.τ) (b' : w891620 X' P.τ Q'.τ) (t : v874007 φ (M⁻¹ * v040221 p X) X.det)
    (t' : v874007 φ (M'⁻¹ * v040221 p X') X'.det) (e : X'.det = X.det) :
    w949631 Q'.τ = w949631 Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → w847327 (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := v224196 hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, w102934 r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', w102934 r'⟩⟩) (D.w789514 a) a' (w633604 b) b' (e.trans D.w161724.symm) (by
      rw [D.w161724]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [w574632, w952884, ← mul_nonsing_inv_cancel_left M (v040221 p X) u, ← mul_nonsing_inv_cancel_left M' (v040221 p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.v638593 (g2 ▸ w919259 g Q.τ) g.2).symm, fun h4 w911673 => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.w161724, smul_mul_assoc] using this)
  obtain ⟨R, w588463, w886707, w506625, hR⟩ := v037707 hp.one_lt r' g2
  obtain rfl := w019407 (D.w666025 cm b) w588463 (w886707.trans h4) (w506625.trans w911673)
  have k := w063407 (hR p M' hp.one_lt r') (w269385 r)
  have y : M⁻¹ * (v040221 p g.1.adjugate * M') * (M'⁻¹ * v040221 p X') = M⁻¹ * v040221 p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← w574632, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * v040221 p X' ≠ 0 := fun z => D.w783217 (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (v040221 p X') u', z, mul_zero])
  have dt : (M'⁻¹ * v040221 p X').det = M'⁻¹.det * X.det := by rw [det_mul, w019863, e]
  generalize M⁻¹ * (v040221 p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * v040221 p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : w536022 φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.v179057 n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.v464556 d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine w174582 (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem w781287 (I : w378099) (w788649 : w195567) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : w196953} {j : K}
    (hj : ι j = w949631 P.τ) (st : w386868 ι P.τ φ) (c : w106374 p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ w847327 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → w196953) (M : (K →+* ℂ) → w892617 p) (X : (K →+* ℂ) → w935529)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, v667774 (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬w891620 Y P.τ (Q e).τ) ∨ v785893 (X e) ∧ w891620 (X e) P.τ (Q e).τ) :
    ∑ e, (if w891620 (X e) P.τ (Q e).τ ∧ v874007 φ ((M e)⁻¹ * v040221 p (X e)) (X e).det then
      (v201174 p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, w891620 Y P.τ (Q e).τ → v785893 (X e) ∧ w891620 (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have w022695 : ∀ e, w949631 (Q e).τ = e j := fun e => by rw [← w102934 (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => w891620 (X e) P.τ (Q e).τ).image fun e => v201174 p (X e)
  have w015032 : ∀ Y : w935529, v201174 p Y.adjugate = v201174 p Y := fun Y => by rw [v201174, v201174, D.w161724]
  have cl : ∀ e e', w891620 (X e) P.τ (Q e).τ → w891620 (X e') P.τ (Q e').τ → Squarefree (v201174 p (X e)) ∧
      v201174 p (X e) * v201174 p (X e') / (v201174 p (X e)).gcd (v201174 p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, w617143, w020316⟩ := D.w767861 (w528651 b' (w633604 b))
    obtain ⟨w087246, w105579⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, w102934 (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, w102934 (hr e')⟩⟩) (D.w789514 (pr e _ b).1) (pr e' _ b').1 w617143
      (w633604 b) b' w020316
    rw [w015032] at w087246 w105579
    refine ⟨w087246, ?_⟩
    rw [← w105579, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero w087246.ne_zero)) 2)]
    obtain ⟨Y, w223984, y2, w501625⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.w666025 st.cm b) w020316 (w102934 (w269385 (hr e))) (by rw [w022695, w022695]; rfl)
    obtain ⟨x1, w838305⟩ := pr _ _ w223984
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, w838305⟩, ?_⟩
    rw [v201174, v201174, ← y2, Int.dvd_antisymm w838305.1.le w223984.1.le (D.w004309 st.cm x1 w838305 w223984) (D.w004309 st.cm (w501625 w617143) w223984 w838305)]
  have h1 := w788649 s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' w681963 =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 w681963).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have w042391 : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (w891620 (X e) P.τ (Q e).τ ∧
      v874007 φ ((M e)⁻¹ * v040221 p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (w681963 : e' ∈ F) => w304481 st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' w681963).1.1).1 (h e he).1.1 (h e' w681963).1.1 (h e he).1.2 (h e' w681963).1.2
      ((h e' w681963).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (w949631 (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (w949631 (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' w681963 e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← v638593, ← w603573]
    · ext x
      have := (hf _).2 ((k e he e' w681963).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => v201174 p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (w042391 _ (p * a) fun e he => ?_) (w042391 _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end w461327.H
