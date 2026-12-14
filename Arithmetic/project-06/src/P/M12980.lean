import P.M33156
import P.M89099

noncomputable section
namespace w439130.v819083
open NumberField Height MvPolynomial Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.w798481
open w439130.V.v878938 w313156
open w439130.w906888 w439130.w906888.w487073
open System
open w439130.V.v817492.w840006
open Fintype (card)

private def w667821 {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem w636737 {n : ℕ} : Function.Injective (w667821 (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [w667821]

private def w553900 {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem w037173 {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    w553900 y ∘ w667821 = y := by
  funext o
  cases o <;> rfl

private theorem w902717 {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (w553900 y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : w553900 y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← w037173 y]
    exact logHeight_comp_le _ _

private theorem w004514 {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def w924005 {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename w667821 Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (w004514 _ _).mpr hΦ.rename_isHomogeneous⟩

private def w067365 {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def w525008 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem w271248 {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => w067365 w s (w525008 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => w067365 w s (w525008 none t)) = 1 := by
      ext s t; simp [w067365, w525008, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => w067365 w s' (w525008 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [w067365, w525008, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [w067365, w525008, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem w959770 {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (w924005 Φ hΦ).v724991 (w553900 y)
      (w067365 fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have w197245 : ∀ o, aeval (w553900 y) (pderiv (w667821 o) (rename w667821 Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename w636737, aeval_rename, w037173]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (w553900 y) (rename w667821 Φ) = 0
    rw [aeval_rename, w037173, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (w553900 y) (pderiv (Sum.inr ()) (rename w667821 Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (w197245 none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, w067365 _ s l *
      aeval (w553900 y) (pderiv l (rename w667821 Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [w067365, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = w667821 (some s) from rfl, w197245,
      show (Sum.inr default : Fin n ⊕ Unit) = w667821 none from rfl, w197245]
    field_simp
    ring

private theorem w288490 {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem w768399 {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem w370836 (w727006 : w155274) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ v088870 B F := by
  obtain ⟨h1, h2, -⟩ := (w727006 F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem w992938 (w727006 : w155274) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : v088870 A F + B ≤ v088870 (A + B + 1) F := by
  obtain ⟨hA1, hA, w106705⟩ := (w727006 F).2 A
  obtain ⟨w821773, hC, -⟩ := (w727006 F).2 (A + B + 1)
  have hmono := w106705 (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * w067547 A F ≤ A * w067547 (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * w067547 (A + B + 1) F :=
    mul_le_mul_of_nonneg_left w821773 (by positivity)
  nlinarith

theorem w829853 : w328407 := by
  intro w727006 E G hG w683356 quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      v992012 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * v088870 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have w767044 := logHeight_nonneg x
  have w819175 : (0 : ℝ) ≤ finrank ℚ F * v088870 (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (w370836 w727006 _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at w819175 ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, w721313 (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have w846707 : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, w768399 hΦ, hx, mul_zero]
  have w832586 : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    w768399 hΦ.pderiv t x
  have w285138 : aeval y (pderiv none Φ) ≠ 0 := by
    rw [w832586]
    exact mul_ne_zero (pow_ne_zero _ w846707) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero w846707 (hz s)
  have w564680 : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [w832586, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ w846707)]
  have w289965 : logHeight y = logHeight x := logHeight_smul_eq_logHeight x w846707
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := w924005 Φ hΦ with hS
  set x' := w553900 y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.w892719 lead := fun _ => rfl
  have hyp : S.v724991 x' (w067365 w) := w959770 hΦ y hyΦ w285138
  have hN : S.w192684 lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have w560680 : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', w618899⟩ := w683356 S lead hl F x' (w067365 w) hyp hN
  have w974735 : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.w349835 (w067365 w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => w067365 w s (w525008 o t)).det) := by
      funext o
      cases o with
      | none => simp [w271248, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, w271248, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ w285138]
    refine (logHeight_mul_le _ _).trans ?_
    rw [w288490, zero_add]
    exact logHeight_comp_le (fun o => (⟨w525008 o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.w349835 (w067365 w))
  have w150941 : ∀ β', w485692 S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have w313712 : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have w818794 : logHeight x' = logHeight x := (w902717 y).trans w289965
  set e := w547824 S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.v810589 lead ⊕ (w757482 S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, w560680]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, v992012 (2 ^ 2 ^ g') (w297194 S lead i) := by
    rintro (s | i)
    · exact w793092 Nat.one_le_two_pow _
    · exact w903527 e.injective (w903527 w636737 (w586498 hb hgg))
  rcases quot g' (S.v810589 lead) (w757482 S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (w297194 S lead) (w924234 e x') (w911957 e x') hcard hρ (w078165 hg2 e x') F
    (x' ∘ e.symm) (fun s => w067365 w s.1 ∘ e.symm) (w988086 x')
    (w019427 x' fun s => w067365 w s.1)
    (w476602 S lead x' (w067365 w) hyp hN) (w330971 e x')
    (fun s => w290366 e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, w152520, w954584, w708344⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have w627885 := w395220 s₀ P
    refine ⟨w456546 s₀ P, P.totalDegree,
      w488378 s₀ (fun s hs h => hs h.symm) w152520, w627885, ?_, ?_⟩
    · refine ⟨w627885.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (w954584.1.trans hE)), ?_⟩
      exact (w370656 s₀ P).trans
        ((w370511 Subtype.val_injective H').le.trans
          (w954584.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (w456546 s₀ P) = 0 := by
        rw [w238464 s₀ P _ hy1, hP, aeval_rename]
        have w559697 : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (w591993 S lead s)).symm
        rw [w559697]
        exact w708344
      have w890153 := w768399 w627885 t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at w890153
      exact (mul_eq_zero.mp w890153.symm).resolve_left (pow_ne_zero _ w846707)
  · right
    let idx : S.Frame → S.v810589 lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have w596599 : w449595 (S.w105166 lead x' (w067365 w)) (S.w794167 lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * v088870 (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => w313712 l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, w560680, nsmul_eq_mul]
            push_cast
            ring
    have w235660 : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ w235660
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have w031928 : ∑ s, w485692 S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [w150941, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have w417284 : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [w560680]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have w285666 : (finrank ℚ F : ℝ) * v088870 (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * v088870 (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (w992938 w727006 (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [w564680]
    rw [w031928, w818794] at w618899
    rw [w818794] at hε
    linarith

end w439130.v819083
