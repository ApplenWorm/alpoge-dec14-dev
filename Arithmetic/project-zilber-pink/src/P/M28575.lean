module
public import P.M07334
public import P.M48425
public import P.M54921
public import P.M10682

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w492919
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)

theorem w726742 (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup w328301} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : w064777 w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (w101753 : ∀ i, D.w858857 i = !![1, -T.v272779 (w.w716396 β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.w231743 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.v276258 P n (w.w716396 β b) : ℤ) : ZMod P) ∉ N'') :
    D.w767388 P ↔ w618067 (v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G) (v893965.w739813 (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.w467740 := hIn hP
  have hι : ∀ x, w.w102800 P x = w.ι P hSp x := fun x => by simp [w178017.w102800, hSp]
  set κ : w637941 P := (((T.w927159 P n).val : ℕ) : w637941 P) with hκ
  have w336326 : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.w898552 hIn hP hn).1
    have hcop : Nat.Coprime (T.w927159 P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.w927159 P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (w637941 P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.v276258 P n (w.w716396 β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (w637941 P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (w637941 P) c : w637941 P) : OnePoint (w637941 P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective (mul_right_injective₀ w336326 (OnePoint.coe_injective h))
  have w925635 : D.v272779 P = e ∘ f := by
    funext i
    simp only [w064777.v272779, w101753 i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.w122054 hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (w702044 (P : ℕ)) := fun c => v343061 (K := w702044 (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((v343061 (K := w702044 (P : ℕ)) (P : ℕ)).injective h)
  have hd : v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G ∘ y = r ∘ f := rfl
  unfold w064777.w767388 w618067
  rw [w925635, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : w637941 P) : OnePoint (w637941 P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ v893965.w739813 (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end w883580.Field.v690086.w492919
