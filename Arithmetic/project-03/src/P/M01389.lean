import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M53693
import P.M93208
import P.M12677

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}

theorem w269095.v784864 (h : w269095 A X π) (h' : w269095 B Y π') {ψ : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g')}
    (l : w270328 X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : v790910.w207321 A →+ v790910.w207321 B, w921563 φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.w464246
  obtain ⟨j', t', p'⟩ := h'.w464246
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.w867373
  obtain ⟨P', hP'⟩ := t'.sg.w867373
  have e1 : ∀ a, P'.symm (N *ᵥ P (v382633 a)) = v382633 (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : w632472 A e →+ w632472 B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.w069986)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := w084821 one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (w350878 A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := w320139 f fun σ s => t.v048702 t' Y.w457948 (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => w350878 B e rfl (by rw [b, p, hf, e1, p'])⟩

end w357067.w664428

end
