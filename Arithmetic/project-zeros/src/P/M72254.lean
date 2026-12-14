module
public import P.M24630

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w504676

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w567058

variable {w : w883580.w178017}

theorem w418227 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, v477383.w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : w131897 → Box Q, w369767 X →
      w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y X) ≤
        √(∑ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
              w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y
              (fun o i => X o (w109165 e π i))) ^ 2 +
          ∑ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi w475534 J k ν hν hk w602379
    w198784 σ' hσ1 w733617 w293437 hΛ R hR1 w043364 s hs w944985 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have he0 : 0 < sc.e := sc.w126749
  have w251178 : sc.e ≤ (sc.T ^ c)⁻¹ := w907243.1.1
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w732630 : (0 : ℝ) < σ' := by linarith
  have w346004 : (0 : ℝ≥0) < σ' := by exact_mod_cast w732630
  have w532320 : 0 < k := by omega
  have w826264 : Fintype.card (Pl ⊕ w776805) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have w351038 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w656636 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans w351038
  set M := max 1 (Fintype.card (Pl ⊕ w776805)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have w209814 : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast w826264)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have w181890 : Fintype.card (Pl ⊕ w776805) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have w563467 : R' ≤ R := Nat.div_le_self R M
  have w214399 : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ w732630]
    have w005050 : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left w209814 (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have w688451 : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have w394784 : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left w394784 w732630.le
    nlinarith
  set w353905 : ∀ α, w889322 w (ZMod (Q α)) := fun α => (J α).tow223076.tow889322 with w885505
  set X' : w131897 → ∀ x, w036964 e Q x := fun o => w154686 e Q (X o) with w628380
  have hX' : w369767 X' := w278959 e hX
  have hUx : ∀ x, w369767 (fun o => X' o x) := fun x => (w834876.mp hX').1 x
  set z : Fin k → ∀ x, w889322 w (w036964 e Q x) := fun v => w083401 e w353905 (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have w041158 : ∀ v x, v477383.w790130 (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact w186456 (fun i => J (w109165 e π i)) (ν v) w214399
    · exact w442271 (J (e (.inr j))) (by linarith [w214399, w743664, hT])
  have hA : (v477383.w482450 hν (s, 1) σ' R fun v => w479061 e w353905 (ν v)).Y X =
      (v477383.w482450 hν (s, 1) σ' R fun v => w889322.v361912 (z v)).Y X' := w221846 e w353905 hν (s, 1) σ' R X hX
  have hB := v477383.w253849 hν hs w532320 w346004 w181890 z w041158 X' hX'
  let F' : ∀ x, w889322 w (w036964 e Q x) := fun x => match x with
    | .inl π => v477383.w482450 hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => w353905 (e (.inr j))
  have w458040 : ∀ x, dist ((v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) w732630.le
    have w116903 : 0 ≤ o := by positivity
    rcases x with π | j
    · have := v477383.w046047 hν hs w532320 w346004 w563467 (fun v => z v (.inl π))
        (fun v => w041158 v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := v477383.w914079 hν hs w532320 w346004 (y := w353905 (e (.inr j))) (w041158 ⟨0, w532320⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((w889322.v361912 fun x => v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y X') ((w889322.v361912 F').Y X') ≤
      Fintype.card (Pl ⊕ w776805) * (4 * o + 22 / σ') := by
    refine (w121177 _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ w776805)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => w458040 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w237185 : w225675 ((w889322.v361912 F').Y X') ^ 2 = ∑ x, w225675 ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (w889322.v361912 F').Y X' = w473002 (Finset.univ : Finset (Pl ⊕ w776805)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      w747687 hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, w225675 ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
              w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y
              (fun o i => X o (w109165 e π i))) ^ 2 +
          ∑ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have w794002 : w225675 ((w889322.v361912 F').Y X') = √(∑ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
                 w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y
                 (fun o i => X o (w109165 e π i))) ^ 2 +
          ∑ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← w237185]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have w631905 : w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e w353905 (ν v)).Y X) ≤
      w225675 ((w889322.v361912 F').Y X') + dist ((v477383.w482450 hν (s, 1) σ' R fun v => w889322.v361912 (z v)).Y X')
        ((w889322.v361912 fun x => v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((w889322.v361912 fun x => v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y X') ((w889322.v361912 F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((v477383.w482450 hν (s, 1) σ' R fun v => w889322.v361912 (z v)).Y X')
      ((w889322.v361912 fun x => v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((w889322.v361912 fun x => v477383.w482450 hν (s, 1) σ' R' fun v => z v x).Y X') ((w889322.v361912 F').Y X') 0]
  have w404670 : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := w379596 sc.T hT hc
  have w275217 : (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ Fintype.card σ := by exact_mod_cast w826264
  have w002406 : (0 : ℝ) ≤ Fintype.card (Pl ⊕ w776805) := by positivity
  have w032394 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ w776805)) + Fintype.card (Pl ⊕ w776805) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ w776805) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (w275217.trans w656636) w251178 he0.le w404670.le
    have e2 : 44 * (Fintype.card (Pl ⊕ w776805) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) w732630.le
    have w694113 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ w776805)) + Fintype.card (Pl ⊕ w776805) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ w776805) * sc.e) + 44 * Fintype.card (Pl ⊕ w776805) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [w694113]
    linarith
  calc w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e w353905 (ν v)).Y X)
      ≤ w225675 ((w889322.v361912 F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ w776805)) +
          Fintype.card (Pl ⊕ w776805) * (4 * o + 22 / σ') := by linarith [w631905, hAB, hBC]
    _ ≤ _ := by rw [w794002]; linarith [w032394]

end w920300.w504676

