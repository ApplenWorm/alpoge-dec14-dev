module

public import P.M70871
public import P.M19182
public import P.M12591
public import P.M79256
public import P.M05796
public import P.M42796
public import P.M01095
public import P.M90789
public import P.M85689

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w180160

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

namespace w710782

theorem w562430 (v : w883580.w178017) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i))
    (E : σ × τ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o) :
    v.v896483 P n a E =
      w381257 Finset.univ fun α => w381257 Finset.univ fun β => v.v439092 P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have w413653 := w684230 hE
  obtain ⟨K, hK, hmem, -⟩ := w525773 (w003893 hE) (x := fun i => w255659 (v.sys P h7) n (a i) (E i))
    fun i => ⟨(w883580.Cone.w005909 (v.sys P h7) (ha i)).w252960 _ (w413653 i),
      (w883580.Cone.w005909 (v.sys P h7) (ha i)).eqv.v062926 (w413653 i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : w131897 → ZMod ((P : ℕ) ^ n)),
      v.v439092 P n b F = (v.core P).v133105 (w255659 (v.sys P h7) n b F) := fun b F => by
    rw [w883580.w178017.v439092, dif_pos h7]
  have e1 := w883580.Core.w544622 (v.core P) Finset.univ (fun i => w255659 (v.sys P h7) n (a i) (E i))
  have w694113 := w883580.Core.w544622 (v.core P) Finset.univ
    (fun α => w381257 Finset.univ fun β => w255659 (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).v133105 (w381257 Finset.univ fun β => w255659 (v.sys P h7) n (a (α, β)) (E (α, β))) =
      w381257 Finset.univ fun β => v.v439092 P n (a (α, β)) (E (α, β)) := fun α => by
    rw [w883580.Core.w544622]; simp only [hc]
  calc v.v896483 P n a E = (v.core P).v133105 (w381257 Finset.univ fun i => w255659 (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [w883580.w178017.v896483, hc]
    _ = (v.core P).v133105 (w381257 Finset.univ fun α => w381257 Finset.univ fun β =>
          w255659 (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [w062227.w010747 hK (w := fun i => w255659 (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [w694113]; simp only [e2]

end w710782

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w875519 {w : w178017 L} {sc : w816080} {S G : ℝ} (hreg : w.w913560 sc.ω S G) (hc : w.w809109 ≤ sc.T)
    (hST : S ≤ sc.T) (w110354 : sc.e ≤ S⁻¹ ^ 14) (w568438 : sc.τ ≤ v918804 S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w464112 sc (q α) (a α))
    (w413779 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, w131897 → w778835 w.D (q α))
    (hX : w369767 (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.w551967 J X) ≤ S⁻¹ ∧
      sc.ω.w953472 S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
        w.w356504 P sc.n sc.τ E (fun α => w.w623945 1 (X α)) →
          dist (w.v040221 P (w.w551967 J X)) (w.v886128.v896483 P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.w231743 sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.w487912
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.w935568
  have he0 : 0 < sc.e := sc.w126749
  obtain ⟨w815779, -⟩ := (w834876 (E := X)).mp hX
  obtain ⟨N₁, w019327⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, w677558⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [w019327]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [w677558]; exact le_max_right _ _
  have w124770 : Fintype.card σ ≤ N₂ := by rw [w677558]; exact le_max_left _ _
  have w490760 : Fintype.card w.D = N₁ := by
    rw [w019327, w.v462080, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w234599 : w.w809109 ≤ S := (le_self_pow₀ (w110546.trans hdc) (by norm_num)).trans hreg.2.2
  have w309757 : (N₁ : ℝ) ≤ S := by rw [← w490760]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [w677558, h0]
      rw [this, Nat.cast_one, mul_one]; exact w309757
    · have : N₂ = Fintype.card σ := by rw [w677558]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at w413779
      rw [this, w019327, mul_comm]; exact w413779
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := w110354.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.w809109 * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.w809109 * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨w424689, w760597, w851138, w507653, w370146, w048978, hR, hB⟩ := w353195.w283887 (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM w234599 w110546 hdc he0
    w110354 sc.w659948 hS₁ hB₁ hS₂ he₂ hB₂
  have w586911 : ∀ α, w.v090508 (w.w713064 (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.w953472 (S⁻¹ ^ 3) fun P => dist (w.v040221 P (w.w713064 (J α) (X α)))
        (w381257 Finset.univ fun τ' => w.v040221 P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.w250156 Finset.univ (N := N₁) (by rw [w019327]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').w252960 _ (w815779 α)).v463997)
      (fun τ' _ => w883580.Field.v690086.w178017.v090508.mono w ((J α τ').approx _ (w815779 α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ w424689
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have w362383 := w883580.Field.v690086.w178017.w805598 w J X w815779
  obtain ⟨hA, hC⟩ := w.w250156 Finset.univ (N := N₂) (Finset.card_univ.le.trans w124770) hN₂
    (fun α => w.w713064 (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (w362383.1 α).2.v463997) (fun α _ => (w586911 α).1)
    (fun _ _ => le_rfl) w507653 w851138 w370146 w048978 (by positivity) hS₂ w760597
  simp only [one_smul] at hA hC
  obtain ⟨hdist, w531659, w740289⟩ := w353195.w785592 (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast w124770) hM he0.le w110354
  obtain ⟨y, hy, w590547⟩ := w883580.Field.v690086.w178017.v090508.mono w hA hR hB w740289
  refine ⟨y, hy, w590547, ?_⟩
  have w599502 := v052466.w600634 sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (w815779 i.1))
  have w015207 := v052466.w600634 sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (w586911 α).2)
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω w599502 w015207) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← w019327]
    linarith
  rintro P hP ⟨⟨w773064, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have w400209 : w369767 (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.w625872 P sc.n sc.τ (E (α, τ')) (fun o => w136914 (w.v072991 τ') (X α o)) := by
    intro α τ'
    refine ⟨(w834876.mp w400209).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have w990265 : (fun o => E (α, τ') o ≠ w.w293067 P sc.n (w136914 (w.v072991 τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.w293067 P sc.n (τ' • w.w623945 1 (X α) o) := by
      funext o; rw [← w.w453859 τ' (X α) o]
    rw [w990265]; exact h
  have w947021 := w710782.w562430 w.v886128 h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).w321324) E w400209
  have w469865 : dist (w381257 Finset.univ fun α => w.v040221 P (w.w713064 (J α) (X α)))
      (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v040221 P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (w121177 _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w660186 : ∀ α, dist (w381257 Finset.univ fun τ' => w.v040221 P ((J α τ').Y (X α)))
      (w381257 Finset.univ fun τ' => w.v886128.v439092 P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (w121177 _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      w773064 (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w019327]
  have w999239 : dist (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v040221 P ((J α τ').Y (X α)))
      (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v886128.v439092 P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (w121177 _ _ _).trans ((Finset.sum_le_sum fun α _ => w660186 α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [w947021]
  calc dist (w.v040221 P (w.w551967 J X))
        (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v886128.v439092 P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.v040221 P (w.w551967 J X)) (w381257 Finset.univ fun α => w.v040221 P (w.w713064 (J α) (X α))) +
          dist (w381257 Finset.univ fun α => w.v040221 P (w.w713064 (J α) (X α)))
            (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v040221 P ((J α τ').Y (X α))) +
          dist (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v040221 P ((J α τ').Y (X α)))
            (w381257 Finset.univ fun α => w381257 Finset.univ fun τ' => w.v886128.v439092 P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc w469865 w999239
    _ ≤ S⁻¹ := hdist

end w920300.v493898.w180160
