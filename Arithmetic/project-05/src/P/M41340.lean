module
public import P.M48503
public import P.M45517
public import P.M94007
public import P.M39874
public import P.M35996
public import P.M88644
public import P.M68039

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w967015 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨w864562, hj⟩ := w513829
  obtain ⟨-, -, -, hmono, -, -, -, -, w642635, -⟩ := w439130.V.w618655.w174552 G w864562
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ w126701 G b' := w642635 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem w649717 {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : w536890 e fun _ : Unit => t) : w854558 e u t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := ht
  have w994600 := (w439130.V.w618655.w951798 Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, w994600 w954584 _, ?_⟩
  · exact fun h => w152520 (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact w757326

private theorem w968506 {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : w854558 e u t) : w854558 e' u t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := ht
  exact ⟨H, w152520, (w439130.V.w618655.w951798 _ τ e e' H H).1 he w954584, w757326⟩

private theorem w598539 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : w536890 e fun _ : Unit => t) : w536890 e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := ht
  refine ⟨H, w152520, w954584, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, w757326, map_zero]

theorem w681055 : w870462 := by
  intro G G' w513829 hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu w003997 w605702 hy w860526 W
  classical
  have w864562 := w513829.1
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w439130.V.w618655.w174552 G w864562
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, w611074, w741145⟩, -, hr, -, w695476, -⟩ := hD
  have w716797 : W = w870462.v220501 θ lam y := rfl
  have w179842 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (w864562.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have w209487 : (g + 2) * (g + 2) ≤ G^[2] g := (w252694 1 g _ _ h2 h2).2.1
  have w866190 : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (w252694 2 g _ _ w209487 ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [w179842]
    refine le_trans ?_ w866190
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp w695476
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, w854558 m₀ u (W i) := by
    intro i
    refine w968506 u hgm₀ ?_
    rcases i with _ | i | w560522
    · exact w649717 u (w598539 (B := C) ⟨μ, hμ0, w611074, w741145⟩)
    · exact w649717 u (w598539 (B := C) (w605702 i))
    · exact w003997 w560522
  obtain ⟨T₀, hind, w240261⟩ := w870462.w728956 hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have w788139 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases w713276 : T₀.Nonempty
  ·
    have w439582 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, w767044, w700477⟩ := w870462.w339210 w864562 hT S g θ hS C N p n o y lam w
      hN w605702 hy w860526 (G m₀) hgm w439582 T₀ w713276 hind w240261
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact w967015 w513829 (by norm_num) le_rfl
    refine ⟨h, (w439130.V.w618655.w951798 _ ℤ _ _ h h).1 hA hb, w767044, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := w700477 F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (w252694 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := w967015 w513829 (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    subst w713276
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (w439130.V.w618655.w951798 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, w152520, w954584, w757326⟩ := w240261 i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have w252474 : μ' ≠ 0 := fun h0 => w152520 (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have w275561 : v992012 (G m₀) μ' := (w439130.V.w618655.w951798 _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 w954584 _
      have w821368 : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have w990265 : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [w990265]; exact w757326
      have w645883 : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact w821368)
        rwa [aeval_rename] at h
      exact w387988.w607049.w782690.w176798 μ' w252474 w275561 (x i) w645883
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have w083233 : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := w788139.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have w723505 : G m₀ ≤ G^[4] b := (w252694 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (w252694 4 b _ _ w723505 h1).1
      have s2 := (w252694 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have w624511 := (w252694 6 b _ _ s2' hd).2.1
      have w704080 : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have w886459 := (w252694 7 b _ _ w704080 w624511).2.1
      exact w886459.trans (w967015 w513829 (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast w083233
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end w387988.w430892
