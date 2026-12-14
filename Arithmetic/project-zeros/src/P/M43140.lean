module

public import P.M28268
public import P.M96762
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M27058
public import P.M12605
public import P.M74183

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w617383 w234091 v663444)

theorem w072237 : w836408 := by
  intro p _ _ m A _ _ Z w512847
  have names : w080701.w369767 fun ω k =>
      w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m) ω :=
    w080701.w188164.w029197 (Function.Embedding.refl ℕ) (1 : w234091 p m) (w585325 A)
  obtain ⟨g, hg⟩ := w080701.conj' names.1 w512847.1 (w080701.w063112.w664926 names w512847)
  have ex : ∃ g : w354531, ∀ k, w205776 g (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold v735729
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end w920300.w296662.w565755
