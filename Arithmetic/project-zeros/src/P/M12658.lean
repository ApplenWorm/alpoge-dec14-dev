module

public import P.M34466
public import P.M57399
public import P.M00198
public import P.M56669
public import P.M37508

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w202097

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.w167928.w008885

variable {w : w883580.w178017}

theorem w582172 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → w189047}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (w415444 : w045493 w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : v568754 w sc h η (Sum.elim P (w391350 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = w817360.w449164 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) w415444.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => w415444.st.ζ (.inr i)
              | .inr i => w415444.st.ζ (.inl i)
            good := fun
              | .inl i => w415444.st.good (.inr i)
              | .inr i => w415444.st.good (.inl i)
            y := w817360.w449164 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) w415444.st.y
            rat := w272972 (v477383.w546029 _) w415444.st.rat
            w305471 := ?_ }, rfl⟩
  intro X hX
  have hX' := w723595
    (v477383.w546029 (w817360.w991289 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := w415444.st.w305471 _ hX'
  have key := w920300.v599355.w139585.w045219 (Equiv.sumComm σ σ) (fun α => (w415444.st.ζ α).tow889322) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show w889322.w467756 _ X = w889322.w467756 _ _
  unfold w889322.w467756
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem w311630 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → w189047}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (w415444 : w045493 w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : v568754 w sc h η (Sum.elim P (w391350 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      v974137 s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.w514595 sc (Q k) (w858600 h η P k.1),
          Le v717220.w481745 (w889322.v361912 fun k => (J k).tow223076.tow889322) (w545507 N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, w551197 w sc (2 ^ e₃) (w858600 h η P k.1), (∀ k, w648824.w464626 (ζ k)) →
        Le (w603319 (v717220.w282623 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (w545507 N s.y) (w889322.v361912 fun k => (ζ k).tow889322) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := w817360.w297026 w415444 N
  obtain ⟨s, hs⟩ := w582172 w415444
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact w892367 (v477383.w546029 _) w415444.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end w920300.v468098.w167928.w202097
