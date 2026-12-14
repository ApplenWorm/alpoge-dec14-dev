import P.M82765
import P.M28071
import P.M07420
import P.M28220
import P.M20639
import P.M13774
import P.M51803
import P.M23309

section

noncomputable section

namespace w403962.w693281


theorem w631426 : w439130.w872128 w713114 := by
  refine ⟨w103461, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk w143865 hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ w513829 hz hρ hu hM w354958
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := w447804 F d hF
  obtain ⟨Nf, w936500, w464790, w945698⟩ := w739084 hT
  have hQ : (0 : ℝ) < ((Q + 1) * w713114 k : ℕ) := by
    have : 0 < w713114 k := by
      unfold w713114 w153122; positivity
    positivity
  obtain ⟨ρ', w815984, w262645, w509412⟩ :=
    w968937 hT k ρ (J / ((Q + 1) * w713114 k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, w803724, hkp, w307406⟩ := w499050 F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk w143865 hnk w936500 w464790 w945698 w815984 w262645 w509412 hC hJ₀ w513829 hz hρ hu
    hM w354958
  have w057951 : ¬ (p : ℤ) ∣ Δ := fun h => w803724 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := w299814 hT p w057951
  refine ⟨p, hp, σ, fun h => w803724 (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    w911264 hT w945698 (fun i => (hρ i).1) w509412 w057951 hσ w307406⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (w103461 k) |>.trans_lt hkp

end w403962.w693281
