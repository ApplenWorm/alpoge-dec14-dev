import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w235537

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem w873980 {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) : M.v129527 (S.w224517 β) = M.v129527 β := by
  ext a
  simp only [w289150.v129527, w289150.Over, Set.mem_ofPred_eq, S.w460929]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem w093545 {S : w753444 L} (β : S.w931005) : S.w224517 β ∈ S.v259673 ↔ β ∈ S.v259673 := by
  simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.w460929]
  exact ne_comm

theorem w270684 {S : w753444 L} (P : Finset S.w931005) (β : S.w931005) :
    (S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P) ↔ (β ∈ P ∨ S.w224517 β ∈ P) := by
  rw [S.w460929, or_comm]

theorem w092773 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (w532320 : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ w532320, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact w738408 hk (add_mem (w738408 hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (w738408 hk' (Submodule.subset_span (by simp)))
      (w738408 hr (Submodule.subset_span (by simp)))

theorem w331931 {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (w702225 Ω F ρ)} (V : ValuationSubring F)
    (hV : w165908 b V) (hc : ∀ i ∈ d, i.c = 1)
    (w162504 : (w410163 d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (w713276 : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' v142819 b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have w240005 : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ v142819 b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [w162504]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ v142819 b d, ∀ j, b (v j) ≤ 1 := by
    intro v w573381 j
    obtain ⟨i, hi⟩ := w713276
    have hv' := w573381 i hi
    rw [hc i hi, one_smul] at hv'
    clear w573381
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [w162504] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have w974735 : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have w761728 : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [w974735 e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact w738408 (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, w240005 j, by simp only [w761728]⟩

theorem w606590 {S : w753444 L} {ρ : ℕ} (X : Frame Ω F) (M : w289150 Ω F S) (P : Finset S.w931005)
    (lam : S.w931005 → Fin ρ → F) (io : S.w931005 → Fin ρ) (β : S.w931005) (u : F)
    (w723954 : ∀ j, lam (S.w224517 β) j = lam β j +
      if (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.w224517 β)) else 0)
    (hx : w351761 M P β ≠ 0) (hy : w351761 M P (S.w224517 β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.w224517 β) ≠ 0) :
    u • w991681 X M P lam (S.w224517 β) = (M.gen X β / M.gen X (S.w224517 β)) •
      ((w351761 M P (S.w224517 β) / w351761 M P β) • (u • w991681 X M P lam β) +
        (u / w351761 M P β) • up F (if β ∈ P ∨ S.w224517 β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.w224517 β ∈ P
  · have e1 : w351761 M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : w351761 M P (S.w224517 β) = M.par (S.w224517 β) := ite_eq_left_of_eq_true _ _ (eq_true ((w270684 P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [w991681, up, w723954, hc, e1, e2]
        field_simp
      · simp [w991681, up, w723954, hc, hj, e1, e2]
        field_simp
    · simp [w991681, up, e1, e2]
      field_simp
  · have e1 : w351761 M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : w351761 M P (S.w224517 β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (w270684 P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [w991681, up, w723954, hc, e1, e2]
      field_simp
    · simp [w991681, up, e1, e2]
      field_simp

theorem v994837 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end w235537

theorem w345802 : w134663 := by
  intro k w265582 hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have w245098 := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.v129527 β, a ∈ V) → w351761 M P (S.w224517 β) / w351761 M P β ∈ V → w514595 t E b.1 d V := by
    intro β hO hr
    have w494166 : ∀ a ∈ M.v129527 (S.w224517 β), a ∈ V := by
      rw [w235537.w873980]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have w054662 := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.w224517 β) V w494166
    have w895881 : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => w895881 (by rw [← hcan, h, zero_mul])
    have w961853 : V.valuation (M.gen E.X β) ≠ 0 := fun h => w895881 (by rw [← hcan, h]; simp)
    have w934044 : V.valuation (M.gen E.X (S.w224517 β)) ≠ 0 := fun h => w895881 (by rw [← w054662, h]; simp)
    have w058217 : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.w224517 β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans w054662.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => w961853 (by rw [h, map_zero])
    have w229887 : M.gen E.X (S.w224517 β) ≠ 0 := fun h => w934044 (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.w224517 β)) = 1 := by
      rw [map_div₀, w058217, div_self w934044]
    have w431140 : M.gen E.X β / M.gen E.X (S.w224517 β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have w592944 : (M.gen E.X β / M.gen E.X (S.w224517 β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : w351761 M P β ≠ 0 ∧ w351761 M P (S.w224517 β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.w224517 β ∈ P
      · have hn : β ∈ S.v259673 :=
          hc.elim (fun h => hP.sub h) fun h => (w235537.w093545 β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (w245098.par β).2.2 hn
        have hpp : M.par β * M.par (S.w224517 β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : w351761 M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : w351761 M P (S.w224517 β) = M.par (S.w224517 β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((w235537.w270684 P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : w351761 M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : w351761 M P (S.w224517 β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (w235537.w270684 P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : w351761 M P β ∈ V := by
      unfold w351761
      split_ifs
      · exact hO _ (w245098.par β).1
      · exact V.one_mem
    have hrel := w235537.w606590 E.X M P lam io β (G β) (hF.w126701 β) hxy.1 hxy.2 hg0 w229887
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ v142819 b.1 d := fun j i hi => by
      rw [hd.w739279.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.w739279.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, w351761 M P β, (G β • w991681 E.X M P lam β).2, hG.w083519.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.w224517 β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • w991681 E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [w991681, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.w083519.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.w224517 β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.w739279.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change w502884 (w648733 d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        w235537.w331931 V hV hd.w739279.1 hd.w739279.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, w235537.w092773 V w431140 w592944 (div_ne_zero hg0 w229887) hr hrel]
    · simp only [w991681, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [w731930, ← hcan, map_mul, map_mul, map_div₀]
      exact w235537.v994837 _ _ _ _ w961853
  obtain ⟨β, hβ⟩ := w265582.centre L Ω F t hB E.X b S M w245098.pre V hV
  rcases V.mem_or_inv_mem (w351761 M P (S.w224517 β) / w351761 M P β) with h | h
  · exact key β hβ h
  · refine key (S.w224517 β) (by rw [w235537.w873980]; exact hβ) ?_
    rwa [S.w460929, ← inv_div]

end w439130.w893729.v024315
