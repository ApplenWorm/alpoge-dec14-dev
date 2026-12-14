import P.M91932

noncomputable section
namespace w439130.v861911.w071360
open Finset V V.v878938 w094451 w442329

namespace w875900

variable (S : System)

open Classical in
theorem w132706 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (Λ : Set (S.σ ⊕ S.ν)) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (I J : S.σ → S.σ ⊕ S.ν) :
    abv (w544777 Λ x v I J) =
      abv (v015178 S v I) * ∏ t, if I t ∈ Λ then abv (x (J t)) / abv (x (I t)) else 1 := by
  rw [w544777, v015178, map_mul, map_prod]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  split_ifs <;> simp [map_div₀]

end w875900

open w875900 in
theorem w426452 : w875900 := by
  intro hW S Λ lead hl F _ x v h hN hΛ abv κ w169478 hκ
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose w283160 hbl using hbl
  have hb : ∀ s, S.β (w283160 (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (w283160 (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hxb : ∀ s, x (w283160 (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rw [hN.2 s, map_one, h0, map_zero] at h1
    linarith
  obtain ⟨I, hI, hlead, w651298⟩ := hW S Λ F x v h hΛ lead abv κ w169478 hκ w283160 hb hmax hxb
  have w398848 : ∀ t l, S.β l = S.β (.inl t) → 0 < v668546 S Λ abv x w283160 l := by
    intro t l hlt
    unfold v668546
    split_ifs with w355081
    · exact abv.pos (hΛ l w355081)
    · rw [hlt]
      exact abv.pos (hxb t)
  have w546108 : ∀ K : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (K t) = S.β (.inl t)) →
      0 < ∏ t, v668546 S Λ abv x w283160 (K t) := fun K hK => prod_pos fun t _ => w398848 t (K t) (hK t)
  have w759487 : v015178 S v Sum.inl = 1 := by
    rw [v015178]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  have hI0 : v015178 S v I ≠ 0 := by
    intro h0
    have h1 := w651298 Sum.inl fun _ => rfl
    rw [w759487, h0, map_one, map_zero, one_mul, mul_zero, zero_mul] at h1
    exact absurd h1 (not_le.mpr (w546108 I hI))
  refine ⟨w283160, I, hI, hb, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hc0 hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨w283160 (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac : v015178 S v I = (∏ s, x (w283160 (S.β (.inl s)))) * (∏ t, S.w794167 lead x (w283160, I, c) t) *
      S.w105166 lead x v (w283160, I, c) := w232360 S h hl hN (w283160, I, c) hI hlead hxb hu
  refine ⟨fun w632629 => hI0 (by rw [hfac, w632629, mul_zero]), fun I' J' hI' hJ' => ?_⟩
  have w209555 : ∀ t, S.β (I' t) = S.β (.inl t) := fun t => congrFun hI' t
  have w973597 : ∀ t, S.β (J' t) = S.β (.inl t) := fun t => congrFun hJ' t
  have hP0 : 0 ≤ ∏ s, abv (x (w283160 (S.β (.inl s)))) := prod_nonneg fun s _ => abv.nonneg _
  have hB : (∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1) ≤
      ∏ t, abv (x (w283160 (S.β (.inl t)))) / v668546 S Λ abv x w283160 (I' t) := by
    refine prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
    · split_ifs <;> positivity
    · unfold v668546
      split_ifs with h1
      · gcongr
        exact hmax t (J' t) (w973597 t)
      · rw [w209555 t, div_self (abv.pos (hxb t)).ne']
  have w036682 : (∏ t : S.v810589 lead, abv (S.w794167 lead x (w283160, I, c) t)) *
      ∏ t, abv (x (w283160 (S.β (.inl t)))) / v668546 S Λ abv x w283160 (I t) =
      ∏ t : S.v810589 lead, if I t.1 ∈ Λ then 1 else abv (S.w794167 lead x (w283160, I, c) t) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => lead (S.β (.inl t)) ≠ t),
      prod_eq_one (s := univ) (f := fun t : {t // ¬lead (S.β (.inl t)) ≠ t} => _) fun t _ => ?_, mul_one,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun t _ => ?_
      unfold v668546
      by_cases w982066 : I t.1 ∈ Λ
      · have hct : c t.1 = 0 := hc0 t w982066
        have hxI : x (I t.1) ≠ 0 := hΛ _ w982066
        simp only [w982066, ite_true, System.w794167, hct, Fin.val_zero, Nat.cast_zero, add_zero, map_div₀]
        field_simp [(abv.pos hxI).ne', (abv.pos (hxb t.1)).ne']
      · simp only [w982066, ite_false, hI t.1, div_self (abv.pos (hxb t.1)).ne', mul_one]
    · have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
      unfold v668546
      rw [hlead t.1 ht, hb t.1]
      split_ifs <;> exact div_self (abv.pos (hxb t.1)).ne'
  have hC := w651298 I' w209555
  calc abv (w544777 Λ x v I' J')
      = abv (v015178 S v I') * ∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1 :=
        w132706 S abv Λ x v I' J'
    _ ≤ abv (v015178 S v I') * ∏ t, abv (x (w283160 (S.β (.inl t)))) / v668546 S Λ abv x w283160 (I' t) :=
        mul_le_mul_of_nonneg_left hB (abv.nonneg _)
    _ = abv (v015178 S v I') * (∏ t, abv (x (w283160 (S.β (.inl t))))) / ∏ t, v668546 S Λ abv x w283160 (I' t) := by
        rw [prod_div_distrib, mul_div_assoc]
    _ ≤ κ ^ Fintype.card S.σ * abv (v015178 S v I) * (∏ t, abv (x (w283160 (S.β (.inl t))))) /
          ∏ t, v668546 S Λ abv x w283160 (I t) := by
        rw [div_le_div_iff₀ (w546108 I' w209555) (w546108 I hI)]
        calc abv (v015178 S v I') * (∏ t, abv (x (w283160 (S.β (.inl t))))) * ∏ t, v668546 S Λ abv x w283160 (I t)
            = (abv (v015178 S v I') * ∏ t, v668546 S Λ abv x w283160 (I t)) * ∏ t, abv (x (w283160 (S.β (.inl t)))) := by
              ring
          _ ≤ (κ ^ Fintype.card S.σ * abv (v015178 S v I) * ∏ t, v668546 S Λ abv x w283160 (I' t)) *
                ∏ t, abv (x (w283160 (S.β (.inl t)))) := mul_le_mul_of_nonneg_right hC hP0
          _ = _ := by ring
    _ = κ ^ Fintype.card S.σ * ((∏ s, abv (x (w283160 (S.β (.inl s))))) *
          ((∏ t : S.v810589 lead, abv (S.w794167 lead x (w283160, I, c) t)) *
            ∏ t, abv (x (w283160 (S.β (.inl t)))) / v668546 S Λ abv x w283160 (I t)) *
          abv (S.w105166 lead x v (w283160, I, c))) := by
        rw [hfac, map_mul, map_mul, map_prod, map_prod, prod_div_distrib]
        ring
    _ = _ := by rw [w036682]

end w439130.v861911.w071360
