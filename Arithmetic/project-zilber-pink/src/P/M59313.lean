import P.M45729
import P.M92101

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w105176
open MvPolynomial w399838.w060607
open w581521.Z (w249891)
open scoped Classical

theorem w418513 (w491099 : w627434) (w281353 : K.w660895) (he : K.w841765) (w296653 : K.w879633) : w092298 := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := w127584 d₁
  obtain ⟨c₂, rfl⟩ := w127584 d₂
  have y := w491099 s κ η I R b n pr
  have w774495 : ∀ k, w524132 (A k R) := fun k => le_trans b (w214441 k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from w774495 11)
  have l1 := one_le_two.trans l
  have r := w214441 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have w253057 : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : v811181 ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : v811181 ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : v811181 ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have w694113 : v811181 ℂ (α × (Option S → ℂ)) = v811181 ℂ α + v811181 ℂ (Option S → ℂ) := Fintype.card_sum
  have w033666 : v811181 ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = v811181 ℂ (α × (Option S → ℂ)) + v811181 ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : v811181 ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := v049081 (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := w962675 R
    have := v032406 (w857491 R)
    rw [w033666, w694113, e2, e1, e0]
    exact le_trans (show _ ≤ w857491 (w857491 R) by nlinarith) ((w461592 (k := 2) b).trans (w894628 (by omega) R))
  have co := w682469.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, w682469 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, w682469 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := w682469.w455305 n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := w682469.w455305 n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have w042049 := w682469.mul (n0.trans (w180749 28 _)) (l.trans (w180749 28 _)) ((x none).mono (w180749 28 _)) p1
  have u : ∀ k ≤ 99, w857491^[k] (A 11 R) ≤ A 12 R := fun k h => (w461592 (w774495 11)).trans_eq (w400815 1 11 R)
  have r1 : A 11 R ≤ A 12 R := w894628 (by omega) R
  have z := w682469.v665726 (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have w074350 := (Nat.le_add_right _ _).trans (w033666.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := w868810 w296653 (w774495 12) (w074350.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ w249891 η ∧ eval p.2 (w455305 R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (w455305 R p.1.1.1) = eval p.2 (w455305 R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((w682469.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((w042049.mono ((Function.iterate_add_apply w857491 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [w400815] at D
  have r2 : A 11 R ≤ A (1 + 12) R := w894628 (by omega) R
  have w570428 : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (w694113.ge.trans (w074350.trans r2))))
  have G := ((w281353 α (Option S) _ _ (c₁, c₂) (w774495 _) ((Nat.le_add_right _ _).trans (w694113.ge.trans (w074350.trans r2))) w570428 D).2 _ (Set.mem_insert _ _)).1
  rw [w400815] at G
  obtain ⟨B, hB⟩ := w984453 m (T := {x | ∃ y, y ∈ w249891 η ∧ eval y (w455305 R c₂) ≠ 0 ∧ x none * eval y (w455305 R c₁) = eval y (w455305 R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, w456038, w475049, w303567, w824431⟩ =>
      ⟨eval y (w455305 R c₁) / eval y (w455305 R c₂), by rw [← mul_div_assoc, w303567, div_self w475049], by rw [funext w824431]; exact h y w456038 w475049⟩
  obtain ⟨B, w971503, w643057⟩ := v791575 (w570428.trans (w894628 (by omega) R)) he (w774495 _) G none hB
  rw [w400815] at w971503
  obtain ⟨Q', w087246, w105579, w358612, w862949⟩ := w681264 w971503 w643057
  refine ⟨Q', ⟨w087246, fun y w456038 w475049 => w862949 _ _ fun w303567 => ⟨y, w456038, w475049, ?_, fun _ => rfl⟩⟩, w105579.trans ?_,
    fun i => (w358612 i).trans (w894628 (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 w303567).1)
  · exact ((Nat.le_mul_self _).trans ((v032406 _).trans (w461592 (k := 1) (w774495 _)))).trans ((w400815 1 _ R).trans_le (w894628 (by omega) R))

end w399838.Z.w105176
