module
public import P.M04769
public import P.M07971
public import P.M72006
public import P.M52460
public import P.M67785
public import P.M67472
public import P.M24199

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w032752 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} {P : σ → w189047} {w161096 : ℕ} [NeZero w161096]
    {t t' : σ} (ht : t = t') (j : w.w514595 sc w161096 ((P t).w321324 h η)) :
    (cast (congrArg (fun u => w.w514595 sc w161096 ((P u).w321324 h η)) ht) j).tow223076.tow889322 = j.tow223076.tow889322 := by
  subst ht
  rfl

theorem w166959 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : v568754 w sc h η P q D R o ε) :
    ∃ s' : v568754 w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
        w648824.w974681 sc (w858600 h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have w617295 : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), v477383.v663963 g (v477383.w546029 g) s.y,
    v477383.w272972 (v477383.w546029 g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have w512847 : w369767 fun o => g (X o) := v477383.w723595 (v477383.w546029 g) X hX
    have h1 := s.w305471 _ w512847
    have h2 := w045219 d (fun α => (s.ζ α).tow889322) _ w512847
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((w889322.v361912 fun a => (s.ζ (d a)).tow889322).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' w285867 J'
    let J : ∀ α, w.w514595 sc (Q' (d.symm α)) ((P α).w321324 h η) := fun α =>
      cast (congrArg (fun t => w.w514595 sc (Q' (d.symm α)) ((P t).w321324 h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have w513829 : ∀ α, (J α).tow223076.tow889322 = (J' (d.symm α)).tow223076.tow889322 := fun α =>
      w032752 (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => w285867 (d.symm α)) J
    have h1 := w854150 hA' (v477383.w546029 g)
    let w137746 : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := w522502 h1 w137746
    have w752278 : w623087 (v477383.v663963 w137746 (v477383.w546029 w137746) (w889322.v361912 fun α => (J α).tow223076.tow889322))
        (w889322.v361912 fun a => (J' a).tow223076.tow889322) 0 := by
      intro A w020695
      have h4 := w045219 d.symm (fun a => (J' a).tow223076.tow889322) A w020695
      have hpi : (w889322.v361912 fun α => (J α).tow223076.tow889322) = w889322.v361912 fun α => (J' (d.symm α)).tow223076.tow889322 := by
        congr 1
        funext α
        exact w513829 α
      show dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y fun o => w137746 (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := w257263 h2 w752278
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (w961946 (w137746 A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      w137746 A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [w617295]
    rfl

theorem w263314 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold w189047.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨w532320, w578897⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : w355499 η ≤ 0 := by
      unfold w355499
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem w011452 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ w480636 ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (w323308 m f α).v364617 m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    v477383.w142918 S S₁ w480636 → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * w480636 ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : v568754 w sc h η (w323308 m f) (fun _ => qs) D R o ε, w117493 s.y ≤ ν →
      ∃ S' : w992209 w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, w648824.w974681 sc (w971719 h η m f) s.y lo U δ →
          w648824.w974681 sc (w971719 h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := w027044
  obtain ⟨c₂, hc₂⟩ := w581474
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ w480636 ν e N E ρ o' ε' w889606 he hSup w034648 hh w100591
    hqz w922698 w275866 w629826 w221290 w080981 hN1 w251034 w234599 w790653 hRS w266954 hR1 w868476 w563615 w908310 w274091 hUT hDE hρ ho' hε' s w109850
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) w889606.1
  have w404670 : 0 < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ w648824.v670591
    exact Real.rpow_nonneg w404670.le _
  have w507653 : (1 : ℝ) ≤ S₁ := by linarith [w080981.w890057]
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [w080981.w414919])
  have hS0 : 0 ≤ S := by linarith [w080981.w414919]
  have w383785 : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have w624816 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w646646 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have w388882 : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have w188816 : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have w229801 : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg w646646 (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr w624816) w229801]
  have w393929 : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right w624816 hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have w589149 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have w250188 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have w937392 : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) w154330
    linarith
  have w310917 : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) w154330
    linarith
  have w759440 : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, w660150, -⟩ := hc₁ (P := w323308 m f) (q := fun _ => qs) N w889606 w388882 hSup w034648 (fun _ => w100591)
    (fun _ => hqz) w922698 (hcz.trans w251034) w080981 hRS (hcz.trans w234599) hD (fun _ => w759440) w937392 w275866 hUT hN1 w790653 w393929
    w266954 w563615 Fintype.card_pos s w109850
  have w132578 : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have w595464 : ∀ p : Fin N × (Λ × Fin (m + 1)), (w674901 m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [w674901]
      push_cast
      exact w221290 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have w557102 : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (w674901 m e p.2) := fun p => by
    simp only [w674901]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact w629826 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, w695448⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => w674901 m e p.2) w889606 w188816 hSup
    (fun p => w034648 p.2) (fun _ => w100591) (fun _ => hqz) w922698 (by rw [w132578]; exact w251034) w080981 hR1
    (by rw [w132578]; exact w234599) w868476 (fun _ => w759440) w310917 w275866 hUT w595464 w557102 hpos s1
  obtain ⟨w624511, w338002⟩ := w166959 (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have w657840 : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have w022138 : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w507653 (by norm_num)) w702144
  have hsum := w263314 η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨w886459, w122819⟩ := v568754.mono (D' := w330231 h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold w330231
      rw [w657840]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [w657840, w132578]
      exact hρ)
    ho' (by linarith) (show v568754 w sc h η (w323308 m fun α : Fin N × Λ => f α.2) (w674901 m e) _ _ _ _ from w624511)
  refine ⟨w886459, fun δ hA => ?_⟩
  have h1 : w648824.w974681 sc (w858600 h η fun p : Fin N × (Λ × Fin (m + 1)) => w323308 m f p.2) s1.y lo U δ := by
    rw [w660150]
    exact w102619 hN1 hA
  have h3 := w338002 lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (w695448 δ h1)
  have h4 : w648824.w974681 sc (w971719 h η m fun α : Fin N × Λ => f α.2) w624511.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [w122819]
  exact w004620 (by linarith) (by linarith) h4

end w920300.v468098.w784141
