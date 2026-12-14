module

public import P.M37677
public import P.M37705
public import P.M99317

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g : ℕ}

private theorem w404147 (M : ℕ) (c : w935068 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M p.1 p.2 c)
      {p | w137641 p.1} := by
  rintro ⟨τ₀, z₀⟩ w242663
  obtain ⟨ε, hε, -, hC⟩ := w049857 g M τ₀ w242663
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : w574215 g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (w503927 (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [w503927, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (w503927 (τ₀ - τ₀), z₀) = ((0 : w574215 g → ℂ), z₀) := by
    congr 1
    funext q
    simp [w503927]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change w304546 M p.1 p.2 c =
      w304546 M (τ₀ + w708874 (w503927 (p.1 - τ₀))) p.2 c
    rw [w475054 (hp.1.sub w242663.1), add_sub_cancel]
  · change w304546 M τ₀ z₀ c =
      w304546 M (τ₀ + w708874 (w503927 (τ₀ - τ₀))) z₀ c
    rw [w475054 (w242663.1.sub w242663.1), add_sub_cancel]

theorem w476435 : w533465 := by
  intro g M
  have hθ : ∀ c : w935068 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => w304546 M p.1 p.2.1 c)
      {p | w137641 p.1} := fun c =>
    (w404147 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | w137641 p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : w935068 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => w304546 M p.1 0 c)
      {p | w137641 p.1} := fun c =>
    (w404147 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | w137641 p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [w011706, w453003, w667951]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [w011706]

end w439130.w611278
