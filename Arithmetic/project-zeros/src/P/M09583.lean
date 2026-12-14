module

public import P.M53687
public import P.M54296
public import P.M51577
public import P.M26983
public import P.M17336
public import P.M01786
public import P.M90789
public import P.M10057
public import P.M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w418197

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456
open w920300.v307400.w350218

open Classical in
theorem w331560 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : w131897 → Box Q, w369767 B →
      w.v090508 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.w953472 (sc.T ^ c₁)⁻¹ fun P => ∀ (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => B o α) →
          dist (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y B))
            ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
              (fun π => w255659 (w.sys P w134757) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                w255659 (w.sys P w134757) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.w126749
  have w251178 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have w056306 : (0 : ℝ) < sc.T ^ c := by positivity
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hR.2.2.2.1
  have w813904 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670.le w195375
  have w221740 : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ w404670.le w813904 c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨w314287, w095984⟩ : ∃ w314287 : ℕ, w314287 = Fintype.card σ + 1 := ⟨_, rfl⟩
  have w430989 : (w314287 : ℝ) = Fintype.card σ + 1 := by rw [w095984]; push_cast; ring
  have w865359 : (1 : ℝ) ≤ w314287 := by rw [w430989]; linarith
  have w031938 : (w314287 : ℝ) ≤ 2 * sc.T := by rw [w430989]; linarith
  have w292498 : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ w857782 (by omega)).trans w221740
  obtain ⟨n1, w570428, w074350, w809400⟩ := w269960 c₁ hT w292498 w865359 w031938
  have w601803 : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    w251178.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have w848723 : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have w254653 : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w417284 : 1 ≤ sc.G := by linarith [sc.w935568]
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; exact w857782)
  have w415612 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := w074350.trans ((pow_le_pow_left₀ (by linarith) w415612 20).trans sc.w659948)
  have hsum := w.w250156 Finset.univ (N := w314287) (by rw [Finset.card_univ, w095984]; omega)
    (by rw [w095984]; omega)
    (fun α => (J α).Y fun o => e.w381272 u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (w314287 : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (w399366 e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (w399366 e u hB α)
      exact ⟨y, hy, hd.trans w601803⟩)
    (fun _ _ => le_rfl) w417284 (by linarith) w848723 w254653 w848723 rfl hΛ
  simp only [one_smul] at hsum
  have hY : (w479061 e (fun α => (J α).tow223076.tow889322) u).Y B =
      w381257 Finset.univ fun α => (J α).Y fun o => e.w381272 u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine w178017.v090508.mono w hsum.1 n1 w570428 ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [w357003]; exact le_self_pow₀ w857782 (by omega)
  have w646646 : 0 < M := by linarith
  have w406952 : M ^ 4 ≤ sc.T ^ c := by
    rw [w357003, ← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
  have w526117 : sc.e ≤ (M ^ 4)⁻¹ := w251178.trans (inv_anti₀ (by positivity) w406952)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ w404670 (by norm_num)]; norm_num; linarith
  have w463283 : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ w404670 hM1
  have w627551 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ w646646 (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', w119154⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have w020018 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]; linarith [sc.w174030, (div_le_one w404670).mpr (show (1:ℝ) ≤ sc.T from w857782)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.w840497]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (w406952.trans (pow_le_pow_left₀ w404670.le w813904 c))
  have w813094 : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [w119154]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.w282656, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [w119154]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have w768970 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.w694196 P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [w768970 P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.w694196 P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.w746105
  have hW : ∀ α, ∃ J' : w.w223076 sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * w001460 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    w178017.w223076.w124723 w (J α).tow223076 (J α).w321324 (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose w003597 w607588 using hW
  obtain ⟨κ, w493070⟩ : ∃ κ : ℝ, κ = sc.e + 4 * w001460 (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨w161096, w398051⟩ : ∃ w161096 : σ → Nat.Primes → Prop, w161096 = fun (α : σ) (P : Nat.Primes) => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
      w239044 τ' E (w136914 fun o => e.w381272 u (B o) α) →
        dist (w.A.w420401 P ((J α).Y fun o => e.w381272 u (B o) α)) (w.v439092 P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have w194011 : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.w953472 sc.e (w161096 α) := by
    intro α _
    have h := (w003597 α).names _ (w399366 e u hB α)
    rw [w607588 α] at h
    rw [w398051, w493070]
    exact h
  have w264725 := v052466.w953472.v873474 sc.ω (v052466.w600634 sc.ω Finset.univ (fun _ => sc.e) w161096 w194011) hsum.2
  have w531659 : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := w251178.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le w404670.le
    have h3 := w188019 c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine v052466.w953472.mono sc.ω w264725 (le_trans le_rfl w531659) ?_
  rintro P - ⟨hnm, w672386⟩ w134757 _ E hE
  have w328243 : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.w833329 π
    rwa [mul_one] at this
  obtain ⟨w041411, w455779⟩ := w728491 (m := (P : ℕ) ^ sc.n) e hK sc.w282656.le hu w328243 hB hE
  obtain ⟨E', w745764⟩ : ∃ E' : σ → w131897 → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.w381272 (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have w424921 : w369767 fun o α => E' α o := by rw [w745764]; exact w041411
  have w110546 : ∀ α, dist (w.A.w420401 P ((J α).Y fun o => e.w381272 u (B o) α))
      (w.v439092 P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [w398051] at h
    refine h (E' α) ⟨w126198 w424921 α, ?_⟩
    rw [w745764]
    exact (w455779 α).trans w813094
  have hc : ∀ α, w.v439092 P sc.n (st α) (E' α) =
      (w.core P).v133105 (w255659 (w.sys P w134757) sc.n (st α) (E' α)) := by
    intro α
    simp [w178017.v439092, w134757]
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := (w.sys P w134757).w500293 w424921
  have w977505 : ∀ α, w255659 (w.sys P w134757) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.w616143 _ (J α).w321324)
  have w974735 : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [w745764]
    funext ω
    exact w831987 e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [w745764]
    funext ω
    exact e.w034583 u _ _ (w807383 e π)
  have w759487 : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [w745764]
    funext ω
    exact e.w034583 u _ _ (w591941 e i)
  have w214820 : (w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w255659 (w.sys P w134757) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          w255659 (w.sys P w134757) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      w381257 Finset.univ fun α => w.v439092 P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← w544622, w739272 w900957 e _ w977505]
    simp only [w974735, hlo, w759487]
  rw [w214820, hY]
  have h2 : dist (w381257 Finset.univ fun α => w.A.w420401 P ((J α).Y fun o => e.w381272 u (B o) α))
      (w381257 Finset.univ fun α => w.v439092 P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (w377017 _ _ _).trans (Finset.sum_le_sum fun α _ => w110546 α)
  have hk := w634441 hT hM1
  have w532320 : 0 ≤ w001460 (2 * τ') sc.T := Real.sqrt_nonneg _
  have w336326 : 0 ≤ κ := by rw [w493070]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : w001460 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [w119154]; exact hk
    rw [w493070]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w357003]
    exact mul_le_mul hcard hκ w336326 w404670.le
  have h4 := w188019 c₁ hT
  have w631905 := dist_triangle (w.A.w420401 P (w381257 Finset.univ fun α => (J α).Y fun o => e.w381272 u (B o) α))
    (w381257 Finset.univ fun α => w.A.w420401 P ((J α).Y fun o => e.w381272 u (B o) α))
    (w381257 Finset.univ fun α => w.v439092 P sc.n (st α) (E' α))
  linarith

end w920300.v307400.w418197
