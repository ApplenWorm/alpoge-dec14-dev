module

public import P.M51188
public import P.M58629
public import P.M93821
public import P.M52190
public import P.M53687
public import P.M62203

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w006246

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w063615 (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      v307400.w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (ζ : ∀ α, w551197 w sc (N α) (st α)), (∀ α, w648824.w464626 (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      w623087 (e.v049779 v (w889322.v361912 fun α => (ζ α).tow889322)) (v307400.w828377 e (fun α => (J α).tow223076.tow889322) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := v307400.w909213 hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl w776805 _ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J ζ _ v Hn J₀ ϖ w573381 w013285 w691000 hJ₀ w328243 hϖ w845218
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg w573381]
  have w069565 := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H w181343 J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := w328243 π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right w013285 (by linarith)
      linarith)
  have w010919 : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq w845218]
  rw [w010919] at w069565
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card w776805) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := w069565 X hX
  have w473831 : w357961.w080701.H (fun o => e.w602819 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    w561867.w518750 e w573381 w013285 (by linarith) X hX w328243
  have hloc : Loc (fun o => e.w602819 v (X o)) := hX.1.comp fun x => e.w602819 v x
  have w254702 : w225675 (w851296 w.A.tow058570 fun o => e.w602819 v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [w761826 hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact w473831.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have w929615 : w225675 (w851296 w.A.tow058570 fun o => e.w602819 v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 w254702
  have w833458 : dist ((e.v049779 v (w889322.v361912 fun α => (ζ α).tow889322)).Y X)
      ((v307400.w479061 e (fun α => (ζ α).tow889322) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((v307400.w479061 e (fun α => (ζ α).tow889322) v).Y X ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o)) _ ≤ _
    rw [dist_comm, w357961.w903466.w809199, w357961.w903466.w889675, NNReal.coe_one, one_mul]
    exact w929615
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have w836543 : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.v049779 v (w889322.v361912 fun α => (ζ α).tow889322)).Y X)
        ((v307400.w828377 e (fun α => (J α).tow223076.tow889322) v N).Y X)
      ≤ dist ((e.v049779 v (w889322.v361912 fun α => (ζ α).tow889322)).Y X)
          ((v307400.w479061 e (fun α => (ζ α).tow889322) v).Y X) +
        dist ((v307400.w479061 e (fun α => (ζ α).tow889322) v).Y X)
          ((v307400.w828377 e (fun α => (J α).tow223076.tow889322) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((v307400.w479061 e _ v).Y X)]
        exact add_le_add w833458 hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left w836543 hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg w845218 hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end w920300.w502244.w006246
