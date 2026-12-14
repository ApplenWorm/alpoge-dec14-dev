import P.M20961
import P.M63942

noncomputable section
namespace w439130.w078010
open NumberField w439130.v274497 w439130.v274497.w434779 w735159
open w439130.One (lead w255620)

namespace w220652
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem w966317 {w : FinitePlace F} {κ : v088177 (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (w068746 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (w633279 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := w042962 (Int.cast_ne_zero.2 (w068746 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [w633279, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, w211331,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact w562421 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [w633279, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem w157697 (w837922 : w255620) (w635243 : v628191) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((v259879 M (w399883 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((v259879 M (w399883 w M)).2 i k) ≤ 1 := by
  unfold v259879
  split_ifs with h
  · set τ := w399883 w M
    obtain ⟨Y, B, w881476⟩ := w635243 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => v409455 M τ p.1 p.2) ⟨(Y, B), w881476⟩
    have hτ : ∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := w837922 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end w220652
open w220652

theorem w234154 : w220652 := by
  intro w837922 w635243 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨w468858, w688553, -, huw, w354342, w313712⟩ := hfin w
  have w407711 := (hu false).1
  obtain ⟨w353262, horder⟩ := hC.2.1 (d.κ₁ w) w468858
    fun j => w399883 w.1 (d.w326119 ch (d.κ₁ w) j)
  replace w353262 : ch.shape (d.w074855 ch w) = d.κ₁ w := w353262
  replace horder : ch.order (d.w074855 ch w) =
      fun j : Fin (s + 1) => w399883 w.1 (d.w326119 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (w633279 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    w966317 w407711 huw w468858.2.2 fun h => (w313712 h).2
  have hM : ∀ (w403562 : ℕ) l w219224, w (d.w326119 ch (d.κ₁ w) w403562 l w219224) ≤ 1 := by
    intro w403562 l w219224
    simp only [w329416.w326119, w688553, w329416.w885375, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (w219224 : ℕ) < w403562 ∧ (w219224 : ℕ) < s
    · simpa [Matrix.mul_apply, w329416.v761929, hk] using (hMin.2.2.1 l ⟨w219224, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, w329416.v761929, hk] using hΦ l (ch.π w403562 w219224)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.w748518 ch (d.w074855 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.w748518 ch (d.w074855 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [w329416.w748518, w353262, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact w157697 w837922 w635243 (fun x y => w.add_le x y) (hM j₀)
  have w316654 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553] using huw
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553] using (w354342 l).1
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (w354342 l).2 using 2
    by_cases w053627 : (d.κ₁ w).kind = 2 <;>
      simp only [w053627, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ w407711, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact w316654.1 _ _ | simp
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact w316654.1 _ _ | simp
  · simp [w308973.v493246, w329416.w758493, w329416.v157218, w329416.w885375, w353262, w688553]
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218] using w316654.2 q.1 q.2

end w439130.w078010
