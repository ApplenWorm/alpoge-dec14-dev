import P.M38824
import P.M84341
import P.M56868
import P.M24179
import P.M75838
import P.M31002

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

open v024315.v156845 w057440

theorem w479557 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : w753444 L} {M : w289150 Ω F S} {P : Finset S.w931005} {ω : Ω} {io : S.w931005 → Fin ρ} {la : Fin ρ → Ω}
    (h : w644832 b M P ω io la) {V : ValuationSubring F} (hV : w165908 b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ v657442 V a (v602622 F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := w738408 (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (w094216 (V := V) a (show _ ∈ v602622 F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← w712604.w642625, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem w211235 : w961062 := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.w721986 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, w513829⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (w467740 F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with w259668
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (v405171.w461785 (P := P) hP.model.pre β))
  have hB' : ∀ β V, w588642 M P β V → w502884 B V = v657442 V (G β * w351761 M P β ^ k β) (v602622 F la) := fun β V hV => by
    rw [w502884, w259668, Finset.coe_image₂, w584077 (u0 β) (w513829 β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, v602622]
  have w643057 : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [w259668, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (w467740 F ρ), w648733 (T.image fun g => (v672741 g 0 0 0 : w702225 Ω F ρ)) = T := fun T => by
    rw [w648733, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => v672741 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (v672741 g 0 0 0 : w702225 Ω F ρ) with w223204
  have g1 : Γ ∪ B ⊆ w648733 d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ w648733 d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [w648733, w223204, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have w855738 : ∀ β ∈ P, up F (v132842 P io la β) ∈ v602622 F la := fun β h => ⟨io β, by simp [v132842, h]⟩
  have w613781 : ∀ β, v132842 P io la (S.w224517 β) = v132842 P io la β := fun β => by simp only [v132842, w011686, hA.w224517]
  refine ⟨d, ((P.image fun β => s β • up F (v132842 P io la β)) ∪ B).image fun g => v672741 g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [w223204, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (w410163 d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.w739279.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [w410163, w223204, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [w410163, Set.image_image, v672741]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (w410163 d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, v672741, w410163] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [w592866, w223204, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [v672741])
  · rw [← (hΓ β V hV).1, show v458770 d V = (w648733 d).sup fun g => V.valuation g.2 by rw [w648733, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : w467740 F ρ => V.valuation g.2) h
    · simp [w643057 g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine w225901 ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact w094216 _ (Set.mem_insert _ _)
      · exact w871686 (Set.subset_insert _ _) (w479557 hl
          (fun _ ha => hV.1 _ (M.w766522 o.k.w482450 hP.model.tow398337 β ha)) _ j)
    · rw [w643057 g h, zero_smul, sub_zero]
      exact w871686 (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (v132842 P io la β₀) - (if β = β₀ ∨ S.w224517 β = β₀ then G β₀ else 0) •
        up F (v132842 P io la β₀) ∈ v657442 V (G β * w351761 M P β ^ k β) (v602622 F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (v132842 P io la β₀)) ▸ w807080 (u0 β) (hs β₀ β V hV) (w855738 β₀ h)
    rw [gi, w502884, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (w467740 F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (w225901 ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact w094216 _ rfl
        · exact w807080 (hR.1.ne β) (hV.1 _ (hR.1.w224517 β)) (by rw [w613781]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.w224517 β = β₀ → G β₀ • up F (v132842 P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (v132842 P io la β)) ⊔ v657442 V (G β * w351761 M P β ^ k β) (v602622 F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.w224517 β ∈ P
      · have := hR.1.w224517 (S.w224517 β)
        rw [S.w460929, M.w873980] at this
        exact w565906 (hR.1.ne _) (hV.1 _ this) (w613781 β ▸ m _ h' (.inr rfl))
      · simp [v132842, h, h', w712604.w972818]

theorem w167319 : w923564 := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, w905690, hφ⟩ := hd.w570199
  obtain ⟨l1, w079641⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := v405171.w461785 (P := P) pre
  have w586492 : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.w265582.w906912 L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have w416359 : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.w224517 β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.w224517 β).1, ← hA.width β h, map_mul, w114336 pre, mul_one]
    have w579066 : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [w351761, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using w579066, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w579066), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have w972570 : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have w779527 : ∀ e ∈ w410163 d, e ∈ v142819 b.1 d := fun e he i hi => by
    rw [hd.w739279.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : v602622 F la ⊆ up F '' v142819 b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, w779527 _ (hd.w739279.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v w573381 => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.w739279.2.ge (Set.mem_insert _ _))
    have := w573381 i hi
    rw [hd.w739279.1 i hi, one_smul, hd.w739279.2] at this
    clear w573381
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, w972570 j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, w588642 M P β V := by
    obtain ⟨β, h⟩ := o.w265582.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (w351761 M P (S.w224517 β) / w351761 M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.w224517 β, by rwa [M.w873980], by rwa [S.w460929, ← inv_div]⟩
  have sl : w734887 E d₀ ⊆ w734887 E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := w999830.w773540 hP hβ.1 β (.inl rfl)
  have w573261 : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • w731036 E.κ (up F e) ∈ v657442 V a' (w734887 E d) := fun a a' e h0 h => by
    convert w807080 h0 h (sl (w079641 β V hβ.1).1) using 1
    rw [← map_smul, w584171, w618290.w587485]
    simp [mul_assoc, w416359]
  obtain ⟨z, m, w617143, m1, w020316, w209388, w066881⟩ : ∃ z m : F, z ^ N * (w351761 M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / w351761 M P β ^ k β ∈ V ∧
      (w351761 M P β ^ 2)⁻¹ • up F (v132842 P io (1 : Fin ρ → Ω) β) = z • up F (v132842 P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ v132842 P io la β * τ) ∈ V ∧ w687699 E.κ (up F (v132842 P io la β)) ∈ v657442 V m (w734887 E d) := by
    by_cases h : β ∈ P ∨ S.w224517 β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [v132842, h, w712604.w972818], by simp,
        by simp [v132842, h, w712604.w972818, ← w584171]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, w911673, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = w351761 M P β * w351761 M P (S.w224517 β) := by
      simp only [w351761, w011686, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.w224517, hk.w224517] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.w224517, S.w460929, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have w780697 := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have w991243 := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ w911673)
    have := x0 β
    have := x0 (S.w224517 β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 w780697 w991243
    refine ⟨(w351761 M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem w780697 (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (w999830.w773540 hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, v132842, h, h']
        field_simp
      · simp [up]
    · convert mul_mem w991243 hβ.2 using 1
      simp only [v132842, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (w687699 _ _)]
      refine w573261 1 _ _ (by simpa using w911673) ?_
      convert w991243 using 1
      simp only [v132842, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.w083519.ne β) (pow_ne_zero (k β) (x0 β))
  have w855738 : v132842 P io la β ∈ w410163 d := hd.w739279.2.ge <| by
    unfold v132842
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, w351761 M P β ^ k β, z, m, v132842 P io la β, (lam β, 1), hG.w083519.ne β, pow_ne_zero _ (x0 β),
    by rw [w905690, h₀.size β V hβ.1], ?_, w779527 _ w855738, ⟨1, _, w855738, (one_smul _ _).symm⟩, pow_mem xV _, w617143, m1, rfl,
    fun g hg => w871686 (Set.insert_subset_insert e1) (w020316 ▸ hd.sec β V hβ g hg), fun g hg => ?_, w066881,
    fun v w573381 => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((w871686 e1).trans le_sup_right)))
      (Submodule.subset_span w573381),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (w094216 _ rfl)))⟩
  · rw [hd.top β V hβ, w731930, ← o.w016175 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using w586492 β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← w584171, map_add, map_smul]
    refine add_mem (w940370 _ ?_ (w020316 ▸ hd.sec β V hβ g hg))
      (w154163 _ (fun s hs => w807080 u0 ?_ (sl hs)) (w079641 β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact w573261 _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact w573261 _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (w972570 j))
    · obtain ⟨i, hi, rfl⟩ := v858877.w470998 hg
      rw [← div_div_eq_mul_div, ← v759039 V (div_ne_zero u0 (w586492 β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) hi

end w439130.w893729.v024315.w386538
