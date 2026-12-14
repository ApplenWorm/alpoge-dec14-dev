module
public import P.M92190
public import P.M82195
public import P.M48302
public import P.M86775
public import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w483135

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456
open w920300.v307400.w776022

open Classical in
theorem w064037 {ω : v052466} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.w953472 ε R := by
  unfold v052466.w953472
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem w156761 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.w953472 (sc.T ^ c₁)⁻¹ fun P => ∀ (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, w406324 ev ∧
            dist (w.A.w420401 P (w851296 w.A.tow058570 (w938815 e v Z) ⊞₂ w851296 w.A.tow058570 (w938815 e v B')))
              ((w.core P).v133105 (w381257 Finset.univ
                (fun π => w372404 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log w716763 / w716763) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC w716763 w513829 w328243 Θ hΘ B' Z hU v w573381
  apply w064037 (inv_nonneg.2 (pow_nonneg (by linarith [sc.w487912]) _))
  intro P w572634 w134757 _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := w106278.2.2.2.1
  have w813904 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ w404670.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
    nlinarith
  have w940100 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w028952 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (w581928 e)
  have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have w182151 : w369767 (v908891 (fun o => w961946 (B' o) (Z o)) Z) := hU.comp (w546029 Φ)
  have w067157 : w369767 (v908891 (w938815 e v fun o => w961946 (B' o) (Z o)) (w938815 e v Z)) := by
    have h2 := w182151.comp (w546029 ((e.w381272 (q := Q) v).prodCongr (e.w381272 (q := N) v)))
    exact h2.comp (w095601 e (Q := Q) (N := N))
  have w655231 : w369767 (v908891 (w938815 e v Z) (w938815 e v B')) := by
    have h1 := hU.comp (w546029 (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (w546029 ((e.w381272 (q := N) v).prodCongr (e.w381272 (q := Q) v)))
    exact h2.comp (w095601 e (Q := N) (N := Q))
  have w814361 : 0 < g.β := lt_of_lt_of_le (pow_pos w404670 c) hβ
  have w607588 : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos w814361 w404670) c
  have w609883 : (Fintype.card Pl : ℝ) ≤ sc.T := w028952.trans w940100
  have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w831171 : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) w813904
  have hLHS : w.A.w420401 P (w851296 w.A.tow058570 (w938815 e v Z) ⊞₂ w851296 w.A.tow058570 (w938815 e v B')) =
      w851296 (w.A.res P) (v908891 (w938815 e v Z) (w938815 e v B')) := by
    rw [← (w878789 (W := w.A.tow058570) w655231.v255836).1, w405871 (A := w.A) P w655231.1]
  have w243978 : w152899 e N (|v| * w716763) 1 := by
    intro π
    have h1 := w328243 π
    rcases w573381 with rfl | rfl
    · simp
    · simpa using h1
  have w912261 : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ w857782 (by omega))
  have w481416 : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have w376869 : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left w376869 (Nat.cast_nonneg _)) (hC.w118401 α)
  have d1 := w920300.v307400.w234407.w725621 (w.A.res P) e v w513829 w912261 w243978 w481416 B' Z hU
  have w195085 : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ w423293 : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have w307765 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.w311812 (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
          rw [div_le_iff₀ w307765, inv_mul_eq_div, le_div_iff₀ w607588]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w620645 : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨w774465, hfB⟩ := w084055 hT hc (by positivity) w620645
  have w307765 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w595136 : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (w307765 _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (w595136 _).ne'),
      Real.log_prod (fun π _ => (w307765 _).ne'), Real.log_prod (fun π _ => (w595136 _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have w068227 : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.w118401 (e.up π)
        nlinarith [w595136 (e.up π)]
      have := Real.log_le_log (w595136 _) w068227
      have := hC.w328857 (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, w829812, w666257, d2⟩ := w920300.v307400.w126139.w857405 (w.A.res P) ((P : ℕ) ^ sc.n)
    (w938815 e v fun o => w961946 (B' o) (Z o)) (w938815 e v Z) w067157 w195085 w774465 hcard
  have w476212 : w152899 e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.w833329 π
    have hH := hC.w587268
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg w607588.le (w307765 _).le
    rcases w573381 with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have w536209 : w369767 (fun o => w961946 (B' o) (Z o)) := w182151.v206528
  have hpr := w892586 e (fun o => w961946 (B' o) (Z o)) w536209 v w607588 w476212 E hE
  have w533035 : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := w106278.1.1
    have he0 := sc.w126749
    have w251178 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      have := sc.w174030
      have : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
      linarith
    have w682388 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) w251178 (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have hτ := sc.w840497
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact w831171
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.w282656
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul w609883 hsum hpos w404670.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨w842066, hfC⟩ := w084055 hT hc (by have := sc.w282656; positivity) w533035
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have w617538 : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have w463900 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 w768970
    have hnl := sc.w746105
    have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have w683593 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left w463900 w143865) hnl
    have w464893 : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have w854642 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg w143865 w464893
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul w609883 w683593 w854642 w404670.le
      _ = sc.T ^ 2 := by ring
  have w789621 : Loc (fun o π => (((w938815 e v (fun o => w961946 (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.w381272 v (w961946 p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have w778106 : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun w820043 π => w820043 (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * w820043 (e.lo π))
  have d3 := w883580.w545772 (w.A.res P) w789621 w778106 hpr w842066 w617538
  have w401429 : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases w573381 with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨w851296 (w.core P).W' w829812, v050344.w982659 (w866599 w666257) w666257, ?_⟩
  rw [hLHS, w864718 w P w134757 sc.n e E hE.1 (v : ZMod (P : ℕ)) w829812 w666257, w401429]
  refine le_trans (dist_triangle _ (w851296 (w.A.res P)
    (v908891 (w938815 e v fun o => w961946 (B' o) (Z o)) (w938815 e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (w001784 (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log w716763 / w716763)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log w716763 / w716763) := by
    refine w121140 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact w208189 hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.w118401 α) (hΘ α)
  have w414016 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (w940100.trans w414016)).trans_eq (Real.sqrt_sq w404670.le)
  exact w850281 hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end w920300.v307400.w483135
