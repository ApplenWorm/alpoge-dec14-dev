import P.M22478

namespace w439130.v240138
open w563048.V IsLocalRing w150982

theorem w911847 (h : w627121) : w002725 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, w825748, w033326 hU, fun _ => w866426, fun _ => w434812, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => w830456 hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (w918562 hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← w825748]
      exact (w918562 hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (w033326 hU) fun x hx => (w918562 m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine w409602 hU (w033326 hU hx) fun w382937 => ?_
    obtain ⟨V, rfl⟩ : ∃ V : v005280 L W, V.V = U := ⟨⟨U, hU, x, w382937⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := v918387 W V.V f
    have w145733 : ¬ w492574 K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ w037300 W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (w148549.not.1 ((mt φ).not.1 w145733))
    have alg : ∀ y ∈ w163803 W.toSubring φ, IsAlgebraic (ResidueField W) (V.v040221 y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := w735181 c
      obtain ⟨w085426, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (w528226 w085426 ((hr φ).2.1.2 ⟨hφ, ha ▸ w425345 P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (w918562 hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 w382937 ?_
    rw [← mul_div_cancel_left₀ x s0, V.w902229 (w528226 hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : v807956 W f' U ≤ v807956 W f U := h'.elim (w621602 hU) fun c => w825748.ge.trans (w621602 hU c)
    exact ⟨le, fun U' hU' e => (w830456 hU hU').2 fun x hx => (w830456 hU hU').1 e x (le hx)⟩

end w439130.v240138
