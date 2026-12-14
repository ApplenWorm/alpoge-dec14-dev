import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w256116 : w335795 := by
  intro w878374 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch w005232 ρ e M H w914168 hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (w878374 L Ω K t x ht hx W G _ _).1 w005232.span hw
      have h1 := (w005232.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (w508209.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := w211147 (M ⟨n, hn⟩) V
        obtain ⟨w, w247127, w187560, w850106⟩ := w914168 V hV _ u hu
        rw [map_one, w247293, one_le_div₀ (w849682 _ V), ← w023851.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact w439119.mp w247127⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [w850106] at hj
        · simp [w187560 j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem w077176 : w505620 := by
  intro w821411 w819823 w776924 w230038 w878374 w022716 w144644 w208019 w105017 w201916 w580726 w210011 w876472 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS w914168 hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, w816711, w337210⟩ := w819823 L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := w230038 ρ
  obtain ⟨w674330, w399631⟩ := w022716 L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, w005232⟩ := w144644 L Ω K t x ht hx B hB W G D (w399631 (w674330.mp hS))
  obtain ⟨s1, s2⟩ := w105017 L Ω K t x ht hx B hB W G D c ch w005232 ρ o e M ho (w674330.mp hS)
  rw [← s2, ← s1.right hB]
  refine w821411 K W (v445937 K) ⟨B, v892529 K t, H, w618655 L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    w776924 L Ω K t x ht hx B hB, w890136, fun _ _ => w303384, fun _ _ h => w658471 h, fun E h => ⟨w337210 E h, hH E h⟩,
    ⟨hp, (hH _ w816711).trans_eq (hB.symm _ _)⟩, w005232.bot, fun A A' h hr => ?_,
    (w201916 L Ω K t x ht hx B hB W G D c ch w005232).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    w876472 L Ω K t x ht hx B hB W G D c ch w005232 hT, hPos L Ω K t x ht hx B hB W G D c ch w005232 ρ e' M' H w914168 hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold v857391 at hr; linarith
      exact_mod_cast this
    obtain ⟨w, w247127, w187560⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => w187560 ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr w247127)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (w878374 L Ω K t x ht hx W G A w).1 w005232.span w187560
    obtain ⟨a1, a2⟩ := w005232.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := w208019 L Ω K t x ht hx B hB W G D c ch w005232 A A' h
    have r1 : ∀ C, v857391 A (j C) = finrank K C := fun C => by rw [v857391, (a3 C).2.2]; push_cast; ring
    have r2 : v857391 A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := w580726 L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := w208019 L Ω K t x ht hx B hB W G D c ch w005232 ⊥ Q bot_le
    simp only [w005232.bot.1, w005232.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, w747348, w583709⟩ := w210011 L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (w747348 i)⟩, by simpa only [a2] using w583709⟩

end w439130.w893729.w657597
