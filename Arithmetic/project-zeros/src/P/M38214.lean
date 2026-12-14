module

public import P.M54296
public import P.M53687
public import P.M99286
public import P.M44625
public import P.M41152
public import P.M78288

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w018246

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456

theorem w440899 {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem w812083 {c : ℕ} {sc : w816080} {g : w566519} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    [DecidableEq σ] {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : w780015 c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w595136 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log w595136 (le_trans (le_mul_of_one_le_right w595136.le (one_le_pow₀ w857782)) (hC.w118401 α))

theorem w943576 {c : ℕ} {sc : w816080} {g : w566519} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805]
    [Fintype σ] [DecidableEq σ] {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : w780015 c sc g e st m l L q₀ N Q Hc)
    (w : w883580.w178017) {Γ : Type} {B' : w131897 → Box Q} {Z : w131897 → Box N} (w182151 : w369767 (v908891 B' Z)) {V : w131897 → Γ}
    (hV : w704569 V (v908891 B' Z)) : w225675 (w851296 w.A.tow058570 V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [w761826 (w182151.1.w966344 hV)]
  refine ((w899499 w182151.1 hV).trans_eq w182151.H).trans ?_
  rw [w440899]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => w812083 hC α
  linarith

theorem w829654 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o))) ^ 2 ≤ w249205 sc.n st + (sc.T ^ c₁)⁻¹ ∧
      w225675 ((w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z)) ^ 2 ≤
        2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      w225675 (w851296 w.A.tow058570 (v908891 (w938815 e 0 Z) (w938815 e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      w225675 (w851296 w.A.tow058570 (v908891 (w938815 e 1 Z) (w938815 e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := w920300.w504676.w952485 (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z w182151
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ w857782 (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) w404670.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
  set w353905 : ∀ α, w889322 w (ZMod (Q α)) := fun α => (J α).tow223076.tow889322 with w885505
  set X : w131897 → Box Q := fun o => w961946 (B' o) (Z o) with w660390
  have hX : w369767 X := v477383.w723595 w876560 (v908891 B' Z) w182151
  set Y : w131897 → Box Q := fun o => e.w381272 u (X o) with w948063
  have hY : w369767 Y := v477383.w723595 (e.w259327 u) X hX
  have hU : ∀ α, w369767 fun o => Y o α := fun α => (w834876.mp hY).1 α
  have w441161 : (w479061 e w353905 u).Y X = w920300.w504676.w473002 (Finset.univ : Finset σ).toList (fun α => (w353905 α).Y (fun o => Y o α)) := rfl
  have hsq : w225675 ((w479061 e w353905 u).Y X) ^ 2 = ∑ α, w225675 ((w353905 α).Y (fun o => Y o α)) ^ 2 := by
    rw [w441161, w920300.w504676.w747687 hY _ (fun α => (w353905 α).mean _ (hU α)) (fun α => (w353905 α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : w225675 ((w479061 e w353905 u).Y X) ^ 2 ≤ w249205 sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, w225675 ((w353905 α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (w081091 sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = w249205 sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ w249205 sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : w225675 (w851296 w.A.tow058570 B') ^ 2 = ∑ α, Real.log (Q α) :=
    w920300.v307400.w816737.w924334 w B' Z w182151
  have w243587 : (w884070 e w353905 u N).Y (v908891 B' Z) =
      (w479061 e w353905 u).Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 B' := rfl
  have h2 : w225675 ((w884070 e w353905 u N).Y (v908891 B' Z)) ^ 2 ≤
      2 * w249205 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [w243587, one_smul]
    have ha := w903466.w603083 ((w479061 e w353905 u).Y X)
    have hb := w903466.w603083 (w851296 w.A.tow058570 B')
    have hle : w225675 ((w479061 e w353905 u).Y X ⊞₂ w851296 w.A.tow058570 B') ≤
        w225675 ((w479061 e w353905 u).Y X) + w225675 (w851296 w.A.tow058570 B') := by
      have h := w933315 ((w479061 e w353905 u).Y X) (w851296 w.A.tow058570 B') 0 0
      rw [w360789] at h
      exact h
    have hs : w225675 ((w479061 e w353905 u).Y X ⊞₂ w851296 w.A.tow058570 B') ^ 2 ≤
        (w225675 ((w479061 e w353905 u).Y X) + w225675 (w851296 w.A.tow058570 B')) ^ 2 :=
      pow_le_pow_left₀ (w903466.w603083 _) hle 2
    nlinarith [sq_nonneg (w225675 ((w479061 e w353905 u).Y X) - w225675 (w851296 w.A.tow058570 B'))]
  have w990265 : ∀ v : ℤ, w704569 (v908891 (w938815 e v Z) (w938815 e v B')) (v908891 B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have w512847 : Z o = Z o' := congrArg Prod.snd h
    show (w938815 e v Z o, w938815 e v B' o) = (w938815 e v Z o', w938815 e v B' o')
    unfold w938815
    rw [hB, w512847]
  exact ⟨h1, h2, w943576 hC w w182151 (w990265 0), w943576 hC w w182151 (w990265 1)⟩

theorem w131142 {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, w849085 m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : w249205 n st ≤ Fintype.card σ * m := by
  have w593734 : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with w168975
    have w475534 : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have w350689 : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le w475534,
            integral_inv_of_pos hlo (hlo.trans_le w475534)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le w475534) hlo)
      _ ≤ 1 := by
          have w164070 : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have w446696 : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, w081091 n (st α) (st α) ≤ m := by
    intro α
    unfold w081091
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact w593734 α j
          · rw [w446696 α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold w249205
  calc ∑ α, w081091 n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem w468951 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • w851296 w.A.tow058570 (w938815 e v Z) ⊞₂ lam • w851296 w.A.tow058570 (w938815 e v B') =
          lam • w851296 w.A.tow058570 (v908891 (w938815 e v Z) (w938815 e v B')) ∧
        w.v090508 (w851296 w.A.tow058570 (v908891 (w938815 e v Z) (w938815 e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z w182151 v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hR.2.2.2.1
  have w410772 : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) w195375) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, w418712⟩ := w250976.1 w182151
  have hgV : w704569 (w938815 e v Z) Z := fun o o' h => by
    show w938815 e v Z o = w938815 e v Z o'
    unfold w938815
    rw [h]
  have w233533 : w704569 (w938815 e v B') B' := fun o o' h => by
    show w938815 e v B' o = w938815 e v B' o'
    unfold w938815
    rw [h]
  have w118556 : w704569 (w938815 e v Z) (v908891 B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have w128546 : w704569 (w938815 e v B') (v908891 B' Z) := fun o o' h => w233533 o o' (congrArg Prod.fst h)
  have hind : Indep (w938815 e v Z) (w938815 e v B') := w418712.symm.mono hgV w233533
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w707410 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have w252779 : H (v908891 B' Z) ≤ sc.T ^ 2 := by
    rw [w182151.H, w440899]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => w812083 hC α
    linarith
  have hA := w920300.v307400.w947691.w381262 w (w938815 e v Z) (w938815 e v B') (w182151.1.w966344 w118556)
    (w182151.1.w966344 w128546) hind hT w410772 ((w899499 w182151.1 w118556).trans w252779) ((w899499 w182151.1 w128546).trans w252779) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.w935568]) 3)
  refine ⟨?_, hA.2⟩
  rw [(w878789 (W := w.A.tow058570) hind).1, w658576]

end w920300.v307400.w018246
