module
public import P.M69642
public import P.M33392
public import P.M49581
public import P.M75980
public import P.M72080

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w904492

theorem w467632 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.w932892 (v385319 p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.w492462) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = w322504.w553964 (E.w977455 e e) - w322504.w553964 (E.w915440 e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.w546686 ℓ (w781849 p e) (E.w915440 e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = w322504.w553964 (w111032 E.tov999155 (d + 1) m (d + 1)) - w322504.w553964 (E.w915440 (d + 1)) ∧
      E.w915440 (d + 1) ≤ w111032 E.tov999155 (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.w199037 ℓ (w111032 E.tov999155 (d + 1) m (d + 1))).map (w781849 p (d + 1)))
          ((A.w199037 ℓ (E.w915440 (d + 1))).map (w781849 p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [w892096]
      · rw [w892096]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have w254759 : w111032 E.tov999155 (d + 1) m (d + 1) ≤ w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1) :=
        w294547 E.tov999155 (by omega) v
      have hlg := w322504.w168669 w254759
      set Δ : ℝ := w322504.w553964 (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) -
        w322504.w553964 (w111032 E.tov999155 (d + 1) m (d + 1)) with hΔ
      have w647932 : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans w254759, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have w424931 := w653189 E hp hoff ℓ d v m
        have hb01 := ((A.w199037 ℓ).monotone w254759)
        have w353666 := ((A.w199037 ℓ).monotone hle)
        have hsplit := w924590.w911570 (A.pl ℓ).T.tow924590
          (v747052.Sub.v146988 (w781849 p (d + 1)) (w353666.trans hb01))
          ((A.w199037 ℓ (w111032 E.tov999155 (d + 1) m (d + 1))).map (w781849 p (d + 1)))
        rw [sup_eq_left.2 (v747052.Sub.v146988 _ hb01), sup_eq_right.2 (v747052.Sub.v146988 _ w353666),
          inf_eq_right.2 (v747052.Sub.v146988 _ hb01), inf_eq_left.2 (v747052.Sub.v146988 _ w353666)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add w424931 (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (w868658 E.tov999155)
  rw [w121484 E.tov999155 (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold v746865.w546686
  apply w924590.w473026 (A.pl ℓ).T.tow924590
  calc (A.w199037 ℓ (E.w977455 (d + 1) (d + 1))).map (w781849 p (d + 1))
      ≤ A.w199037 ℓ ((E.w977455 (d + 1) (d + 1)).map (w837720 ℚ (w781849 p (d + 1)))) := A.w536965 ℓ _ _
    _ = A.w199037 ℓ ((E.w915440 (d + 1)).map (w837720 ℚ (w781849 p (d + 1)))) := by
      rw [w668174.w110156, ← E.w515711 (d + 1) hoff.1, E.w203641 (d + 1) hoff]

end w883580
