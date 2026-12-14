module

public import P.M41889
public import P.M58629
public import P.M48366
public import P.M23301
public import P.M62551
public import P.M52599
public import P.M74183

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w851819

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

private theorem w101038 {w : w883580.w178017} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → w889322 w Γ)
    (X : w131897 → Γ) : (w974497 F).Y X = w381257 Finset.univ fun i => (F i).Y X := by
  unfold w974497 w381257
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem w255560 {X' : Type} [MetricSpace X'] [w903466 X'] [v767560 X'] {𝒦 : Set X'}
    (h : w062227 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : w381257 s u ∈ 𝒦 := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem w635237 {X' : Type} [MetricSpace X'] [w903466 X'] [v767560 X'] {𝒦 : Set X'}
    (h : w062227 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : w530770 z (w381257 s u) = ∑ i ∈ s, w530770 z (u i) := by
  have e1 : w381257 ({()} : Finset Unit) (fun _ => z) = z := by simp [w381257]
  have := h.w456797 (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem w710394 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] (e : w561867 Pl w776805 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.w342685 1 Q α)] (ha : e.w077896 1 Q) (hT : w648824.w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 1 Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : w131897 → Box (e.w342685 1 Q)) (hX : w369767 X) :
    w225675 ((w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).Y X) ≤
      Real.sqrt (∑ α, w081091 sc.n (st' α) (st' α)) + Fintype.card σ * w648824.v670591 sc 1 := by
  classical
  have w327966 := (w834876 (E := fun α ω => X ω α)).1 hX
  have w723382 : ∀ π, w369767 fun o => w208934 e (Q := Q) 1 π (X o) :=
    fun π => w723595 (w550591 e ha π) X hX
  obtain ⟨U, w563258⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).tow223076.tow889322.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, w546845⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (w757713 π).tow223076.tow889322.Y (fun o => w208934 e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : w776805 → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).tow223076.tow889322.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ w776805 → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have w031074 : ∀ α, (x α).v463997 = 0 ∧ v050344 (fun ω => X ω α) (x α) ∧
      w225675 (x α) ^ 2 ≤ w081091 sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := w327966.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, w563258]
        refine ⟨(J' (e.up π)).tow223076.tow889322.mean _ hu, (J' (e.up π)).tow223076.tow889322.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).w099495 w hu)).2
      · have hu := w723382 π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, w546845]
        refine ⟨(w757713 π).tow223076.tow889322.mean _ hu, ?_, ?_⟩
        · refine v050344.mono ((w757713 π).tow223076.tow889322.fix _ hu) ?_
          intro ω ω' h
          simp only [w208934, w561867.w146183, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.w342685 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((w757713 π).w099495 w hu)).2
    · have hu := w327966.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).tow223076.tow889322.mean _ hu,
        (J' (e (Sum.inr i))).tow223076.tow889322.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).w099495 w hu)).2
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 w327966.2 (fun α => ⟨w518011 (w031074 α).1, (w031074 α).2.1⟩)
  have w062960 : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have w262958 : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using w062960 (Sum.inl (π, 0))
  have w169742 : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using w062960 (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using w062960 (Sum.inr i)
  have hf : (w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).Y X =
      w381257 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ w381257 Finset.univ I := by
    show (w974497 _).Y X ⊞₂ (w974497 _).Y X = _
    rw [w101038, w101038, w563258, w546845, hId]
    rfl
  have w674165 : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => w209780.box _ (w262958 π) _ (w169742 π)
  have hfm : w381257 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ w381257 Finset.univ I ∈ 𝒦 :=
    w209780.box _ (w255560 w209780 _ w674165) _ (w255560 w209780 _ hIm)
  have hfx : w381257 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ w381257 Finset.univ I = w381257 Finset.univ x := by
    have h1 := w209780.w159539 (s := ({()} : Finset Unit))
      (u := fun _ => w381257 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ w381257 Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [w381257] using h1
    intro z hz
    rw [Finset.sum_singleton, w209780.add _ (w255560 w209780 _ w674165) _ (w255560 w209780 _ hIm) z hz,
      w635237 w209780 _ hz w674165, w635237 w209780 _ hz hIm,
      ← e.sum_comp (fun α => w530770 z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => w209780.add _ (w262958 π) _ (w169742 π) z hz
  have hreg := w154686 w327966.2 (x := x) (y := x) (fun α => ⟨(w031074 α).1, (w031074 α).2.1⟩)
    (fun α => ⟨(w031074 α).1, (w031074 α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, w081091 sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, w251178⟩ := hT
  have w715732 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.w126749.le
  have hsq : w225675 (w381257 Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (w031074 α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w736210 : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have w138878 : w648824.v670591 sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold w648824.v670591
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ w648824.v670591 sc 1 ^ 2 := by
    rw [w138878]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add w404670, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right w251178 w404670.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add w404670]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg w404670.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have w801486 : 0 ≤ w648824.v670591 sc 1 := Real.rpow_nonneg w404670.le _
  have hsG := Real.sq_sqrt w736210
  have w615067 := Real.sqrt_nonneg G
  have w619423 : w225675 (w381257 Finset.univ x) ^ 2 ≤ (√G + c * w648824.v670591 sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * w648824.v670591 sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have w911673 : c * w648824.v670591 sc 1 ^ 2 ≤ c ^ 2 * w648824.v670591 sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg w615067 (mul_nonneg hc0 w801486)]
  calc w225675 (w381257 Finset.univ x) = √(w225675 (w381257 Finset.univ x) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
    _ ≤ √((√G + c * w648824.v670591 sc 1) ^ 2) := Real.sqrt_le_sqrt w619423
    _ = √G + c * w648824.v670591 sc 1 := Real.sqrt_sq (by positivity)

end w920300.w502244.w851819
