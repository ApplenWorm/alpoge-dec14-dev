module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w313156 NumberField Height MvPolynomial Module w439130.V.w618655 w439130.V.v878938

namespace w299671

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem w499395 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (w424165 h.1) 98 b)

private theorem w920146 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : v721114 β m H) (hmn : m ≤ n) : v721114 β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem w392457 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end w299671

open w299671 in
theorem w785298 : w787850 := by
  intro w285893 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 w557112 w573381 w447984
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.v475981 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    w285893 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, w557112, w573381, w447984⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, w920146 hs (w499395 hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, w300917]
    gcongr
    · exact w392457 F
    · exact_mod_cast w499395 hL _

end w439130.V.w618655.w798481
