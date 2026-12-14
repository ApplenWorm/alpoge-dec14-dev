import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w336682

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem w873980 {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) : M.v129527 (S.w224517 β) = M.v129527 β := by
  ext a
  simp only [w289150.v129527, w289150.Over, S.w460929]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem w842525 {S : w753444 L} (β : S.w931005) : β ∈ S.v259673 ↔ S.w224517 β ≠ β := by
  simp [w753444.v259673]

theorem w093545 {S : w753444 L} {β : S.w931005} (h : β ∈ S.v259673) : S.w224517 β ∈ S.v259673 := by
  rw [w842525] at h ⊢
  intro e
  rw [S.w460929] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem w538751 [w030724 Ω F] (hC : w325526) {S : w753444 L} {M : w289150 Ω F S} {β : S.w931005} {c : Ω}
    {q : F} (hp : M.par β ∈ M.v129527 β) (hp' : M.par (S.w224517 β) ∈ M.v129527 β)
    (hc : M.par β * M.par (S.w224517 β) = algebraMap Ω F c) (hc0 : c ≠ 0) (w573381 : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.w224517 β).1 (M.par (S.w224517 β)) = 1) (h1 : q * M.par β ∈ M.v129527 β)
    (h2 : q * M.par (S.w224517 β) ∈ M.v129527 β) : q ∈ M.v129527 β := by
  have hpq : M.par β * M.par (S.w224517 β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have w725059 : M.par (S.w224517 β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.w633397 Ω F x _ _ hpne w725059
    rw [hc, hC.w041664 Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left w725059
    have e2 := hC.w633397 Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, w573381, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem w021695 {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def v968951 {ρ : ℕ} {S : w753444 L} (X : Frame Ω F) (M : w289150 Ω F S) (P : Finset S.w931005)
    (lam : S.w931005 → Fin ρ → F) (G a a' : S.w931005 → F) (j : Fin ρ) (β : S.w931005) : F :=
  G β * (a β * (w351761 M P β / M.gen X β) * lam β j +
    a' β * (w351761 M P (S.w224517 β) / M.gen X (S.w224517 β)) * lam (S.w224517 β) j)

omit [Algebra L Ω] in
theorem w972931 {S : w753444 L} {M : w289150 Ω F S} {G : S.w931005 → F} (hG : w076709 M G) (β : S.w931005) :
    M.v β.1 (G β) ≤ w422934 M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end w336682

open w336682 in
theorem w594845 : w894571 := by
  intro k w265582 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.w482450
  have w833363 := k.loc.coord L Ω F t hB E.X b S M hpre
  have w741284 := k.loc.w140320 L Ω F t hB E.X b S M hpre
  have w391614 := k.loc.w083519 L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (w391614 β).2.1
    simp [w289150.w393737, h0] at h
  have w028192 : w885911 M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (w351761 M P β) ≤ 1 := fun β => by
    unfold w351761
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (w351761 M P (S.w224517 β)) ≤ 1 := fun β => by
    unfold w351761
    split_ifs
    · have h := (hpre.par (S.w224517 β)).1.2.2
      rwa [S.w460929] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - v968951 E.X M P lam G a a' j β) / G β ∈ M.v129527 β := by
    intro j
    refine w265582.w233169 L Ω F t hB E.X b S M hpre G ∅ hG.w083519 w028192 (v968951 E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨w610600, w194727, w319248⟩ := hσ β
      obtain ⟨w020163, w521532, w132073⟩ := hσ (S.w224517 β)
      rw [S.w460929] at w132073
      rw [w873980] at w020163 w521532
      obtain ⟨R, hR⟩ := (hSp β).1
      have w130204 : ∀ z, z ∈ M.v129527 β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have w723954 := hF.w126701 β j
      unfold v968951
      rw [S.w460929]
      by_cases hc : (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at w723954
        have hn : β ∈ S.v259673 := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := w093545 (hP.sub h)
          rwa [S.w460929] at h'
        have hx : w351761 M P β = M.par β := ite_eq_left hc.1
        have hy : w351761 M P (S.w224517 β) = M.par (S.w224517 β) := ite_eq_left (by rw [S.w460929]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.w224517 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (w741284 β hn).1] at w319248 w132073
        obtain ⟨e1, e2, w694113⟩ := w021695 (l := lam β j) (hG.w083519.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) w319248 w132073
        rw [w723954, hx, hy, (w741284 β hn).1, e1]
        have hu : G (S.w224517 β) / G β ∈ R := (w130204 _).1 (hG.w083519.w224517 β)
        refine w538751 hC (hpre.par β).1 (by rw [← w873980]; exact (hpre.par (S.w224517 β)).1) hpp hc0
          (w833363 β).2.2.1 (w833363 (S.w224517 β)).2.2.1 ?_ ?_
        · rw [e2, w130204]
          exact R.sub_mem ((w130204 _).1 w194727) (R.mul_mem hu ((w130204 _).1 w020163))
        · rw [w694113, w130204]
          exact R.sub_mem ((w130204 _).1 w610600) (R.mul_mem hu ((w130204 _).1 w521532))
      · rw [ite_eq_right hc, add_zero] at w723954
        rw [w723954]
        have e : G (S.w224517 β) * (a (S.w224517 β) * (w351761 M P (S.w224517 β) / M.gen E.X (S.w224517 β)) * lam β j +
            a' (S.w224517 β) * (w351761 M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (w351761 M P β / M.gen E.X β) * lam β j +
              a' β * (w351761 M P (S.w224517 β) / M.gen E.X (S.w224517 β)) * lam β j) = 0 := by
          linear_combination lam β j * w319248 - lam β j * w132073
        rw [e, zero_div, w130204]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (w351761 M P (S.w224517 β) * ((lam (S.w224517 β) j - f j) / M.gen E.X (S.w224517 β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.v259673
        · have w723954 := hF.w126701 β j
          rw [(w741284 β hn).1]
          by_cases hc : (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at w723954
            have hy : w351761 M P (S.w224517 β) = M.par (S.w224517 β) := ite_eq_left (by rw [S.w460929]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.w224517 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : w351761 M P (S.w224517 β) * ((lam (S.w224517 β) j - f j) / -M.gen E.X β) =
                -(w351761 M P (S.w224517 β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [w723954, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.w305471 β j)
            · rw [map_inv₀, (w833363 β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at w723954
            rw [w723954, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.w305471 β j)
        · have ho : S.w224517 β = β := by
            by_contra h
            exact hn ((w842525 β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.w305471 β j)
      have hb : ∀ β, M.v β.1 (v968951 E.X M P lam G a a' j β - σ * f j) ≤ w422934 M G β.1 := by
        intro β
        obtain ⟨w610600, w194727, w319248⟩ := hσ β
        have e : v968951 E.X M P lam G a a' j β - σ * f j = G β * (a β * w351761 M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (w351761 M P (S.w224517 β) *
              ((lam (S.w224517 β) j - f j) / M.gen E.X (S.w224517 β)))) := by
          rw [w319248]
          unfold v968951
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (w972931 hG.w083519 β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' w610600.2.1 (hxx β)) (hF.w305471 β j)
        · rw [map_mul]
          exact mul_le_one' w194727.2.1 (second β)
      intro i P₁ P₂
      have e : v968951 E.X M P lam G a a' j ⟨i, P₁⟩ - v968951 E.X M P lam G a a' j ⟨i, P₂⟩ =
          (v968951 E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (v968951 E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : w877358 Ω F | x.v121985 (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.v494659 0 (E.h j)})).Finite := by
        refine hG.w083519.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.w907986 Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra w373821
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at w373821
      obtain ⟨w736210, hK0, w767044⟩ := w373821
      apply hx
      have w330382 : M.Over x (M.sp x) := Or.inl rfl
      have w794129 : M.Over x (S.w224517 (M.sp x)) := Or.inr (S.w460929 _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.v129527 β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.w130204 Ω F x _).2 (hz.1 x h)
      have w890597 : ∀ {z : F}, x.v121985 z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.w130204 Ω F x _).2 (Or.inr ?_)
          rw [x.w926864 hC.w633397 h0, hz]
          rfl
      have w967377 : G (M.sp x) ∈ x.R := (hC.w130204 Ω F x _).2 (Or.inr w736210.ge)
      have w180800 : E.v674267 x.R j ∈ x.R := by
        unfold Ext.v674267
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.w130204 Ω F x _).2 w767044
      have w006897 : ∀ β', M.Over x β' → w351761 M P β' ∈ x.R := fun β' h => by
        unfold w351761
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have w885669 : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.v674267 x.R j * (M.gen E.X β')⁻¹ -
            (E.v674267 x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem w180800 (w890597 (by rw [(w391614 β').1 x h]; exact hK0)))
          ((hC.w130204 Ω F x _).2 (hF.reg β' x h j))
      have e : v968951 E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * w351761 M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * w351761 M P (S.w224517 (M.sp x)) *
            (lam (S.w224517 (M.sp x)) j / M.gen E.X (S.w224517 (M.sp x)))) := by
        unfold v968951
        ring
      rw [e]
      exact (hC.w130204 Ω F x _).1 (mul_mem w967377 (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 w330382) (w006897 _ w330382)) (w885669 _ w330382))
        (mul_mem (mul_mem (toR (hσ _).2.1 w330382) (w006897 _ w794129)) (w885669 _ w794129))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - v968951 E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have w357647 := hG.w083519.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [w991681, v968951, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [w991681, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end w439130.w893729.v024315
