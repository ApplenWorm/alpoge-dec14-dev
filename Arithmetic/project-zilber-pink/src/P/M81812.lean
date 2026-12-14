module

public import P.M49949

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma w680981 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b w128421 v : Fin g → ℂ} (hw : w = u + α') (hb : w128421 = β' + b)
    (w573381 : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ w128421)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb w573381
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma w000706 {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def w215823 {m : ℕ} (hm : 0 < m) (e h : w935068 g 2) :
    w935068 g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), w000706 hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), w000706 hm _ _⟩)

private def w658555 (τ : Matrix (Fin g) (Fin g) ℂ) (e : w935068 g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma w644268 {m : ℕ} (hm : 0 < m) (e h : w935068 g 2) :
    w581133 (4 * m) (w215823 hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma w354143 {m : ℕ} (hm : 0 < m) (e h : w935068 g 2) :
    w451533 (4 * m) (w215823 hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [w215823] <;> ring

private lemma w275062 {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : w935068 g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ w667951 (4 * m) τ (w215823 hm e h) =
      K * w304546 2 τ (w658555 τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold w667951 w304546
  rw [← tsum_mul_left]
  refine tsum_congr fun n => w680981 hτ ?_ ?_ ?_
  · funext j
    simp only [w215823, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [w215823, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [w658555, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem w119967 : w053349 := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose w996693 w829616 using fun e : w935068 g 2 => H g τ hτ (w658555 τ e)
  refine ⟨Finset.univ.image fun e => w215823 hm e (w996693 e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact w354143 hm e (w996693 e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [w644268]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [w644268, w644268, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : w935068 g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨w215823 hm e (w996693 e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [w644268]
  · simp only [w787330, map_prod, eval_X, w453003]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := w275062 hm hτ.1 e (w996693 e)
    rw [hθ]
    exact mul_ne_zero hK (w829616 e)

end w439130.w611278
