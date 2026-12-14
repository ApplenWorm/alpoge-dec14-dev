import P.M53953
import P.M10376
import P.M99787

noncomputable section

namespace w439130.v917244

open w351061 NumberField MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750
open Fintype (card)

namespace w603376

theorem w896654 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : v664142 g₁ e₁ Λ₁ x) : v664142 g e Λ x := by
  obtain ⟨s, hs, u, htan, w477261, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (w251550.w586498 hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases w477261 n (hn.trans hg) T with h | h
  · exact Or.inl (w251550.w211533 he h)
  · exact Or.inr h

theorem w111543 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, w536890 e fun _ : Fin 1 => x l) : v664142 g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (w951798 (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end w603376

open w603376 in
theorem w406177 : w186184 := by
  intro base w159613 G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, w513829⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← w513829]
  have w632629 : 0 ≤ J := w513829 ▸ Finset.sum_nonneg fun l _ => w387988.w552000 (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    w513829 ▸ Finset.single_le_sum (fun l _ => w387988.w552000 (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have w242498 : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.v269580 g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.w188650 g)
  have w103918 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.v904578 (i := 2) (hH.up h2 (by norm_num)) (hH.v049081 (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.v073861 (hH.v073861 w103918)) (by norm_num)
  by_cases w740289 : J < H g₀
  · refine w896654 le_rfl hb le_rfl (w111543 _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (w242498.trans (hH.v269580 _).le)) ((hxJ l).trans w740289.le)
  · have w619423 : (H g₀ : ℝ) ≤ J := not_lt.1 w740289
    have w562617 : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.v269580 g₀))).trans w619423
    have w617340 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have w919710 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, w640087⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have w774704 : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := w159613 F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul w617340 (add_le_add (hxJ _) w562617)
          (by linarith [w387988.w552000 (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right w919710 w632629
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, w269988, w845670⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard w774704
        (w640087 H g₀ J w619423)
    have w618864 : g ≤ g₁ := w242498.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) w845670 (hι.trans w618864) (hF.trans w618864) hx0
      fun l k => ha (l, k)
    refine w896654 w618864 ((hGH g₁).trans ((hH.1 w269988).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left w632629 (by positivity) (by exact_mod_cast Nat.add_le_add_right w618864 1)

end w439130.v917244
