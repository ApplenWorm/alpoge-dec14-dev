import P.M92971
import P.M99259
import P.M53140
set_option autoImplicit false

open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Fintype (card)
open scoped Classical
noncomputable section
namespace w756626.K
namespace w020736
variable {σ τ : Type} {g : ℕ}
theorem w679965 {P : MvPolynomial σ w687479} (h : v071449 g P) (o : 1 ≤ g) (i : σ) : v071449 (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, w845910 (by omega)]⟩
theorem v952775 (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, w456828.Le j (w456828.T 0 (U 0 g)) g := .v570375 ((w187501 0 g).trans (w456828.w433651 0 _))
  w839805 0 5 (.add (.mul (.add x .v952775) (.pow (.add x .v952775) x)) (.add (.add x x) .v952775))

theorem w319400 (w455305 : w316072) (w271994 : w955294) (w641148 : w710439) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ w687479)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ w687479)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (m768693 : ∀ p' : Ideal (MvPolynomial τ w687479), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : w009786 (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := w641148 w687479 w687479
  obtain ⟨q, hq, w087246, w105579⟩ := lift K H p hH m768693
  have n := v952775 g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((w919638 (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := w187501 _ _
  have w603763 : ∀ l, v071449 (U 1 (U 1 g)) (gen H l) := fun l =>
    ((w455305 K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (w679965 ((w229669 (g := g + 2) (by omega) (w649945 (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).w876644 (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (w271994 K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap w687479 K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (w603763 l)).1 (h l)
  simp only [Set.mem_setOf_eq, w105499] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => v105279 (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨w105579 f h.1 μ, ?_⟩)
    (e.le (w087246 P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((w092504 μ f).trans h.2).trans (w018871 (w018871 (c := 2) le_rfl))
end w020736
open w020736
theorem w842544 (w455305 : w316072) (cmp : w720146) (w271994 : w955294) (w712678 : w314714) (w641148 : w710439) : w511577 := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (v952775 g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (w001567 w687479 (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 w448691 w891873 using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := w641148 w687479 K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) w687479 => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have w603763 : ∀ l, v071449 (U 1 g) (rename (e721402 l) (map (algebraMap ℤ w687479) (H l))) := fun l =>
      (((w455305 K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (w006661 g.le_succ (w448691 l))).mono (by omega)).w876644 (by omega) (w671434 l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (e721402 l) (map (algebraMap ℤ w687479) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (w603763 l)).1 (h l)) fun l => (ev _).2 ((w455453 _ l _).trans ((aeval_map_algebraMap w687479 _ _).trans (w891873 l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : w001567 w687479 z = w001567 w687479 (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (w020736.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ w687479) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ w687479).injective_int (e.trans (map_zero _).symm))) (w001567 w687479 z) (hp z (w997872.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := w187501 _ _
    exact ((w712678 K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => w677186 (Sum.elim y a) (by omega) (.inr l)).mono (w018871 (w018871 (c := 21) le_rfl))
  · choose H H0 w776185 w891873 using h
    have u : U 1 g ≤ U 11 g := w185369
    exact ((w712678 K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (w319400 w455305 w271994 w641148 (by omega) c' (fun l => rename (e721402 l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (w776185 l)) _ (fun l => (w455453 _ l _).trans (w891873 l))
        fun p _ hH le => w020736.min (z := Sum.elim y a) i H0 p hH le)).mono (w018871 le_rfl)
  · have s := (w712678 K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact w677186 a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := w677186 a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans w185369, w266739 (g := U 1 (U 35 (U 1 g))) (w018871 (w018871 (c := 36) le_rfl))
      ((w455305 K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (w247931.1 m))
    exact s.2.le (J := ⊥) (fun P e w603763 => by_contra fun n => z ⟨P, n, w603763, e⟩) e

end w756626.K
