module
public import P.M50906

@[expose] public section

noncomputable section
namespace w439130.v875870.w474686
open w351061 MvPolynomial NumberField Module Height w439130.V w439130.V.w618655 w439130.V.w214750

private def w725796 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : w198150 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem w586498 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : v992012 e Q) (he : e ≤ e') :
    v992012 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem w211533 {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : w536890 e t)
    (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb he, hz⟩

private theorem w002415 {σ : Type} (e : ℕ) : v992012 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem w864752 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : w260337 g P T)
    (hg : g ≤ g') : w260337 g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => w211533 (h.2.2.1 b) hg, fun j => w586498 (h.2.2.2 j) hg⟩

private theorem w888603 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : w260337 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  simp only [v294081.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem w734658 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G)
    (hH : w805659.w797880 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : w260337 g P T) (hσ : ∀ l, w854558 g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) (hz : w845992 (G^[8] g) (P.x ∘ T) z) :
    w536890 (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := w888603 hP
  have w476207 : w854558 (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (w725796 P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have w502249 : ∀ l, w854558 (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (w725796 P T hP.2.1) (G g) _ _ (w211533 (hσ l) (hG.w016201 1 g)) w476207).2.1
  have w887369 : (w725796 P T hP.2.1).w889322 (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => w211533 (hP.2.2.1 b) (hG.w016201 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.w016201 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.w016201 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.w501751]
    exact IntermediateField.mem_top
  have hquot : ∀ l, w913216 (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (w725796 P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) w887369 (w502249 l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.w016201 3 g
  obtain ⟨p, q, hpq, w137697⟩ := hH (G (G (G g))) P T σ (w864752 hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.v073861 (hG.v073861 (hG.v073861 (hG.v073861
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (w211533 (hP.2.2.1 b) (hG.w016201 8 g))
  have w492202 : ∀ l, σ l ∈ z.A := fun l => hz _ (w211533 (hσ l) (hG.w016201 8 g))
  rcases w137697 F (z.val ∘ P.x) (w998336 z hxA) with hE | hle
  · exact Or.inl (w211533 hE h4)
  right
  have w401600 := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have w579418 : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← w921950 z hxA, ← (hpq l).2, hq, zero_mul, v767216]
        rfl
      rw [w579418, logHeight_zero]
      exact w401600
    · have w521305 : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : w854558 (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (w725796 P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => w211533 (hP.2.2.1 b) (hG.w016201      4 g))
          ⟨p 0, 1, (hpq 0).1, w002415 _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have w453839 : w854558 (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        w211533 w476207 (hG.w324033 (i := 1)              (j := 5) (by norm_num) le_rfl)
      have w029467 : w854558 (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [w521305]
        exact (hS.1 (w725796 P T hP.2.1) _ _ _ hp0 w453839).2.1
      have w150807 : w854558 (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (w725796 P T hP.2.1) _ _ _ w029467 w029467).2.2.2.1
      have w004919 : q ∈ z.A := hz _ (w211533 w029467     (hG.w324033 (i := 6) (j := 8) (by norm_num) le_rfl))
      have w467187 : q⁻¹ ∈ z.A := hz _ (w211533 w150807   (hG.w324033 (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (v122144 z w004919 w467187 hq).2
      have w239453 : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← w921950 z hxA, ← (hpq l).2, v939105 z w004919 (w492202 l)]
        rfl
      rw [w239453, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end w439130.v875870.w474686
