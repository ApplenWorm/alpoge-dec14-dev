module

public import P.M09698
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w028150

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w773326 {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {w643525 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => w643525 a d) (hsnd : ∀ p d, (act p d).2 = w643525 p.2 d)
    {y : w889322 w (Φ × Γ)} {z : w889322 w Δ} {δ : ℝ} (h : Le act y z δ) : Le w643525 (w889322.proj y) z δ := by
  have h₁ := v477383.w522502 h (Equiv.prodComm Γ Φ)
  have h₂ := v477383.w432844 h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : v477383.w623087 (v477383.push (v477383.v663963 (Equiv.prodComm Γ Φ) (v477383.w546029 _) y))
      (w889322.proj y) 0 := by
    intro A _
    show dist (v477383.w085893 _ A) (w889322.w642889 y A) ≤ 0
    unfold v477383.w085893
    split_ifs with hU
    · have hs : w369767 (v908891 hU.choose A) := by
        simpa [v908891] using
          v477383.w723595 (v477383.w546029 (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [w889322.w576534 y hU.choose A hs]
      have w990265 : (fun o => (Equiv.prodComm Γ Φ) (v908891 A hU.choose o)) = v908891 hU.choose A := by
        funext o
        simp [v908891]
      show dist (w831599 A (y.Y fun o => (Equiv.prodComm Γ Φ) (v908891 A hU.choose o))) _ ≤ 0
      rw [w990265, dist_self]
    · have hC : ¬ ∃ C : w131897 → Φ, w369767 (v908891 C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [v908891] using
          v477383.w723595 (v477383.w546029 (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold w889322.w642889
      rw [dif_neg hC]
      simp
  have h₃ := v477383.w257263 h₂ hn
  rwa [mul_zero, add_zero] at h₃

end w920300.Filter.w028150
