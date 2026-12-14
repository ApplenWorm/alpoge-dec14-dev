module
public import P.M09399
public import P.M93498
public import P.M12133

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

theorem w607616 (h1 : w435419) (h2 : w744537) (h3 : w000218) (h4 : w039734) (h5 : w739912) (w911673 : w101390) :
    w872128 w949398 := by
  classical
  refine ⟨w161663, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd w143865 hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ w417636 hz hρ hu hM w840199
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, w070265, w291209, hNe⟩ := h2 F d θ f Δ co hT
  have w332728 : (0 : ℝ) < (((Q + 1) * w949398 k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (w562147 k))
  obtain ⟨ρ', w457600, w770969, w194284⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * w949398 k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' w332728).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, w057951, hpk, w307406⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd w143865 hn hs
    w070265 w291209 hNe w457600 w770969 w194284 hC hJ₀ w417636 hz hρ hu hM w840199
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => w057951 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => w057951 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (w161663 k)) hpk, hσ, ?_⟩
  exact w911673 F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd w143865 hNe (fun i => (hρ i).1) w194284 hΔ hσ w307406

theorem w399296 (t0 : w712963) (t1 : w649861) (t2 : w758753) (w823203 : w017354) (w748634 : w042526)
    (n1 : w744537) (r1 : w000218) (e0 : w866732) (e1 : w641066) (a1 : w739912)
    (x0 : w287446) (x1 : w185250) (w838305 : w430231) (w862646 : w926291) (w023185 : w318627) (w330657 : w066906) (w291764 : w478317)
    (w252284 : w083777) (w736149 : w918721) : w872128 w949398 :=
  w607616 (t0 t1 t2 w823203 w748634) n1 r1 (e0 e1) a1 (x0 x1 w838305 w862646 w023185 w330657 w291764 w252284 w736149)

end w439130
