module
public import P.M42319
public import P.M41762
public import P.M50762
public import P.M55197
public import P.M25690

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

theorem w785510.w355196 (w887421 : w162056) (hs : s.w026923) {V : w084521 hT s d Ω}
    {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (w559672 s)}
    (h : ∀ o, w785510 V pivot A c δ o) (hΛ : ∀ o, (h o).w351979 = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := w785510.w047196 hs h hΛ
  obtain ⟨c', w911698, hc'⟩ := w785510.w286295 s c
  obtain ⟨ρ₀, w150613, hρ⟩ := w189896.w875848 w887421 (fun o => (V.X o).finrank_eq) V.v207317
    (w559672.v022429 Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min w150613 (div_pos w150613 w911698), fun o hsize => ?_⟩
  have w513829 := V.v207317 o
  have w013210 : ∀ l, (h o).w931462 l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have w703215 : ∀ v, (h o).w404215 v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have w276932 : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have w505463 : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ w911698] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, w703215 v⟩) (fun w => ⟨_, w013210 w.maximalIdeal⟩)
    ((w194980.w582833 _).trans w276932)
    (fun w z hz => by
      have := ((hD o).2.w867625 (w013210 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (w703215 v)).1 z hz).trans (Real.exp_le_exp.2 w505463))
  have hU := (h o).w222319
  have hq := (h o).q_pos
  rw [w651601 hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.w867625 (w013210 w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (w703215 v)).2)] at hlt
  have w463900 : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [w463900] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).w887930
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def w785510.v243971 {V : w084521 hT s d Ω} {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : w785510 V pivot A c δ o.1) :
    w785510 (V.v663963 Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  w931462 := h.w931462
  w404215 := h.w404215
  q_pos := h.q_pos
  w222319 := h.w222319
  w796742 := h.w796742
  w141350 := h.w141350
  w417486 := h.w417486
  w687456 := h.w687456
  w887930 := h.w887930
  w431075 := h.w431075
  w409131 := h.w409131
  w517418 := h.w517418

theorem w084521.w221577 (w887421 : w162056) (hs : s.w026923) (V : w084521 hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.w306839 hδ
  obtain ⟨ρ, hρ, hP⟩ := w751304 (S := Fin (w406514 s.σ.g 4) × Set (w559672 s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : w785510 V pl.1 A c δ o, h.w351979 = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ w052486 hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right w052486 (by linarith [V.v207317 o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := w785510.w355196 w887421 hs (V := V.v663963 Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : w785510 V pl.1 A c δ o, h.w351979 = pl.2}) =>
          w785510.v243971 (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun w024830 w618899 => by obtain rfl : w024830 = pl := w618899; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.w351979) ⟨o, hc, rfl⟩ hsize

end w439130.w250134
