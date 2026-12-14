module

public import P.M53687
public import P.M54296
public import P.M51577
public import P.M58996
public import P.M38963
public import P.M09583
public import P.M75087
public import P.M82891

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w658711

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456

private theorem w649290 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (h : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (v : ℤ) :
    w372404 S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      w255659 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂ := by
  rw [w896503 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem w924603 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      sc.ω.w953472 (sc.T ^ c₁)⁻¹ fun P => ∀ (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ w012213 : (w.core P).W'.M.F, w406324 w012213 ∧
            dist (w.A.w420401 P ((w884070 e (fun α => (J α).tow223076.tow889322) (ν v) N).Y (v908891 B' Z)))
              ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
                (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ w070244 : (w.core P).W'.M.F, w406324 w070244 ∧
            dist (w.A.w420401 P (w851296 w.A.tow058570 (w201639 e Z) ⊞₂ w851296 w.A.tow058570 (w201639 e B')))
              ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
                (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ w070244)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))))
              ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
                (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨w929975, hA⟩ := w920300.v307400.w418197.w331560 (c₁ + 2)
  obtain ⟨w593578, hP⟩ := w920300.v307400.w856066.w648510 (c₁ + 2)
  obtain ⟨w151872, hI⟩ := w920300.v307400.w834923.w003860 (c₁ + 2)
  refine ⟨max w929975 (max w593578 w151872), ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have w970366 : w929975 ≤ c := le_trans (le_max_left _ _) hc
  have w860387 : w593578 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w906234 : w151872 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w109544 : w369767 fun o => w961946 (B' o) (Z o) :=
    v477383.w723595 (w876560 (Q := Q) (N := N)) _ hU
  have w493937 : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c w860387 w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c w906234 w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c w970366 w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ w109544).2
  have w264725 := v052466.w953472.v873474 sc.ω
    (v052466.w953472.v873474 sc.ω (v052466.w600634 (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have w387345 : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have w602379 : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w053627 : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine v052466.w953472.mono sc.ω w264725 ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right w053627 hy
    nlinarith
  rintro P - ⟨⟨w573381, hi⟩, hh⟩ w134757 _ E hE
  have := (w.core P).dense
  have w833458 : ∀ (π : Pl) (t : ℤ),
      w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      w255659 (w.sys P w134757) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ w255659 (w.sys P w134757) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have w713276 : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, w849085 sc.n (st α) := fun α =>
      ⟨(hCS.w321324 α).1, (hCS.w321324 α).2.1, (hCS.w321324 α).2.2.1,
        fun j hj => (hCS.w321324 α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact w649290 (w.sys P w134757) (hst _) (hst _) (fun j μ _ => (hCS.w284285 π j μ).2.1)
      (w357961.w080701.w188164.w644385 (E := E) hE.1 w713276) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨w851296 (w.core P).W' B', v050344.w982659 (w866599 w493937) w493937, ?_⟩
    simp only [w833458]
    exact (w573381 v (Finset.mem_univ v) w134757 E hE).trans w387345
  · obtain ⟨w070244, w429416, hd⟩ := hi w134757 E hE
    exact ⟨w070244, w429416, hd.trans w387345⟩
  · simp only [w833458]
    exact (hh w134757 E hE).trans w387345

end w920300.v307400.w658711
