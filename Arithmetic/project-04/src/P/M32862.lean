module
public import P.M66931
public import P.M83746
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870 w439130.w056610.w637777 Real

namespace w841388

theorem w731044 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : w012146 g P T u) : w012146 g' P T u :=
  ⟨fun l => w968506 h (hu.1 l), hu.2⟩

theorem w671253 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : w464824 g P T e t b) : w464824 g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := hr
  exact ⟨w864752 h h1, h2, h3.trans h, h4.trans h, fun j => w968506 h (h5 j),
    w968506 h w911673, h7, w376869⟩

theorem w584223 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : v294081 K F} (h : e ≤ e')
    (hz : w845992 e' y z) : w845992 e y z :=
  fun f hf => hz f (w968506 h hf)

theorem w000879 (hP : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (v038148 b) = 1) : w.bound (v038148 a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : v038148 b = v038148 a * ⟨c, hcpos⟩ := PNat.eq (by simp only [v038148, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (v038148 a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end w841388

open w841388 in
theorem w325572 : w841388 := by
  intro hP G G' w513829 hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := w513829.1
  have w723954 : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.w519721 (hj.trans (hG.w016201 99 g))).trans (by simpa using w513829.2 g)
  have key : ∀ j ≤ L, ∃ u', w012146 (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.w965591 u')) ^ e ∨
        exp (j * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u)) ≤ w (z.val (P.w965591 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, w573381, hv1, w574403⟩ := ih (by omega)
      have w940972 : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.w324033 (by omega) le_rfl
      rcases w574403 with hstop | w846333
      · exact ⟨v, w731044 hmono w573381, hv1, Or.inl hstop⟩
      · have w462811 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := w462811 ▸ w723954 (j + 1) w940972
        have w163131 : g ≤ G^[j] g := hG.w016201 j g
        obtain ⟨v', hv', w876626, w952551⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (w671253 w163131 hreg) w573381 F z w (w584223 hle hz)
          (w000879 hP _ hle hw) ht hv1
        refine ⟨v', w462811 ▸ hv', w876626, ?_⟩
        rcases w952551 with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u))
              = exp (((1 : ℕ) : ℝ) * w877358.w370835 (.inr w)) *
                  (exp ((j : ℝ) * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * w877358.w370835 (.inr w)) * w (z.val (P.w965591 v)) :=
                mul_le_mul_of_nonneg_left w846333 (exp_pos _).le
            _ ≤ w (z.val (P.w965591 v')) := h
  obtain ⟨u', hu', w257856, w574403⟩ := key L le_rfl
  exact ⟨u', w731044 (w723954 L hL) hu', w257856, w574403⟩

end w439130.w534333
