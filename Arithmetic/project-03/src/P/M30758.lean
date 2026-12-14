import P.M77920
import P.M92506
import P.M39144

open w217432 v790910 w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A B C : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {π : w811617 (Fin g) →+ v790910.w207321 A}
variable {l : ℕ}

theorem w930677 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 n'} {N : ℕ} (h : v463352 Ω Ω' φ N)
    (w976298 : w421579 Ω) (w492681 : w421579 Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (v382633 a) = v382633 (φ i a)) ∧
      ∀ F, w750543 Ω' 1 F → w750543 Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, v159054 1 (v382633 (φ i w)) F = F) →
        v159054 1 (v382633 w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => w001332 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => w983094.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, w134848]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨w750543.v227210 w976298 (l := fun _ => 1) (fun _ => w492681)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => w983094.induction_on
      (p := fun x => w443008 Ω' (T i x) = A i *ᵥ w443008 Ω x) x
      (isClosed_eq (by unfold w242173.K.w443008 w040329; fun_prop) (by unfold w242173.K.w443008 w040329; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [w242173.K.v159054, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end w357067.w664428

end
