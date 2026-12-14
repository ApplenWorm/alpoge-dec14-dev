module
public import P.M25431
public import P.M85243
public import P.M26956
public import P.M38826
public import P.M84256
public import P.M52893
public import P.M81327
public import P.M42440
public import P.M68831
public import P.M12722
public import P.M03364
public import P.M42909
public import P.M17219
public import P.M37323
public import P.M92413
public import P.M64312
public import P.M95100

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875.w909358

open w883580 w357961 w357961.w080701 w903466 w920300

theorem w573004 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' w856897 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (w856897 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) (hU : w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    w369767 (fun ω k => w606825 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((w856897 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := w357961.w075803.w110713.w523873 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (w606825 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, w606825]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact w572606 h1

theorem w175750 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ w942090 n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem w553334 (hH : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.w514595 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : w131897 → ZMod (q' α)), w369767 X →
        |w225675 ((ζ' α h).Y X) ^ 2 - w081091 sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : w131897 → ∀ k : σ × Fin N, ZMod (q k.1), w369767 X → w.v090508 (y.Y X) R D o ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.w726261 (Q j) (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω (Q j) (A j) X)) →
    ∀ (w856897 : σ → ℕ) [∀ α, NeZero (w856897 α)], (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : w131897 → v476208 N ch q w856897) (Z : w131897 → w441683 N ch q q'), w369767 (v908891 C Z) →
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, w942090 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.v090508 (pre N ch q q' w856897 y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨w473844, w686387, w534117⟩ := w870027
  obtain ⟨w151872, hI⟩ := w430795.w824627 hH
  obtain ⟨w010438, hB⟩ := w124906.w114818 hH
  obtain ⟨cN, w821411⟩ := w680706.w030592 w473844 w686387
  refine ⟨max (max (max w151872 w010438) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ w693152 w423161 ζ' hζ' y R D o ε hy
    hR1 w043364 hD1 w750152 w122121 w687105 w316566 hε2 m Q A hm hQ w869645 hL hA' hprim w856897 _ w815254 hcop w924071 C Z w858106
  have w906234 : w151872 ≤ c := by omega
  have w536415 : w010438 ≤ c := by omega
  have w133564 : cN ≤ c := by omega
  have w009678 : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.w297860
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.w687568]
  have w639091 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.w265841
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have w406952 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have w390833 : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have w647120 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt w390833
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have w113635 : 0 ≤ w887499 sc g := by
    unfold w887499
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.w751549.le) (Real.exp_pos _).le
  have ht : ((w887499 sc g).toNNReal : ℝ) = w887499 sc g := Real.coe_toNNReal _ w113635
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := w612520 N ch q q' w856897 w C Z w858106
  have w221785 : w369767 (fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) := by
    have e : (fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) = fun ω k => w606825 ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact w573004 ch X₁ E X' hU
  obtain ⟨hyA, w590547⟩ := hy _ w221785
  have hC : w369767 C := w858106.v206528
  have w928473 : w357961.w080701.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    w795434.w003628 N ch q w856897 (by linarith) hfr.w221366 Q A w815254 hL C hC
  have hnx : w225675 (w851296 w.A.tow058570 C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [w761826 hC.1]
    exact w928473
  have w719159 : w225675 (w851296 w.A.tow058570 C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := w254753 w.w727006 hC.1 w647120 (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact w928473)
  have w890316 : w.v090508 ((S ^ 10).toNNReal • w851296 w.A.tow058570 C)
      (w680706.w115787 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (w680706.w862294 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.v090508 ((S ^ 10).toNNReal • w851296 w.A.tow058570 C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.w727006 hyr _, by
        rw [w903466.v039638]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine w883580.w178017.v090508.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have w368571 : (1 : ℝ) ≤ w680706.w115787 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold w680706.w115787
    have w379370 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le w647120 h4
    have hl := Real.log_nonneg w379370
    have h1 := mul_le_mul w647120 (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le w639091 h2
  have w653026 : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact w639091
    exact_mod_cast this
  have w965737 : o ≤ 1 := w687105.trans (inv_le_one_of_one_le₀ w639091)
  have w467514 := w534117 w (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) (w851296 w.A.tow058570 C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (w680706.w115787 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (w680706.w862294 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (w887499 sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.w726261 P (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)
      ((w887499 sc g).toNNReal • w851296 w.A.tow058570 C))
    (y.mean _ w221785) hyA (w690848 hC.1) hnx w890316 hR1 w390833 w368571
    (by unfold w680706.w862294; positivity) hT w122121 w965737 w653026 (fun P _ => le_rfl)
  have w168498 : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have w662413 : ∑ P ∈ Finset.univ.image Q, Real.log P * w.w726261 P (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)
        ((w887499 sc g).toNNReal • w851296 w.A.tow058570 C) =
      ∑ j, Real.log (Q j) * w.w726261 (Q j) (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)
        ((w887499 sc g).toNNReal • w851296 w.A.tow058570 C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have w119461 : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have w913280 := hB c w536415 w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ w869645 hA' hprim w856897 w815254 w924071 C Z w858106
    (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) w316566 w590547 hnx
  have w804638 : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, w942090 sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        w887499 sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.w726261 (Q j) (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)
        ((w887499 sc g).toNNReal • w851296 w.A.tow058570 C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (w913280 j) (w119461 j)
    linarith
  have hIp := hI c w906234 w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' w693152 w423161 ζ' hζ' m Q A hm hQ w869645 hL
    hA' w856897 w815254 hcop w924071 C Z w858106
  have w985184 : w530770 (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) (w851296 w.A.tow058570 C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := w357961.w903466.w000746 (w851296 w.A.tow058570 C) (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)
      (w.w300709 N J fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k)
    rw [w044525 (w851296 w.A.tow058570 C), w044525 (w851296 w.A.tow058570 C)] at hd
    have hm := mul_le_mul w719159 w590547 dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have w769612 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.w419725]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.w804391]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.w654594.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w009678))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have w363308 := w920300.w593375.w356763.w066774 w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) w769612 he
    (fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k) w221785
  rw [Fintype.card_prod, Fintype.card_fin] at w363308
  have w515559 : w225675 (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := w920300.w502244.w217180.w491613 (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)
      (w.w300709 N J fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k)
    have h2 : w225675 (w.w300709 N J fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact w363308
    linarith
  obtain ⟨w840424, hRS, w114576, w378312⟩ := w821411 c w133564 sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, w942090 sc.n (a α))
    (w530770 (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k) (w851296 w.A.tow058570 C))
    (w225675 (y.Y fun ω k => v482624 N ch q q' w856897 (C ω, Z ω) k)) hR1 w043364 hD1 w750152 w122121 w687105 w316566 hε2
    (Finset.sum_nonneg fun j _ => w119461 j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (w119461 j) (Finset.sum_nonneg fun α _ => w175750 _ _)))
    w985184 (w903466.w603083 _) w515559
  refine ⟨_, _, w840424, hRS, w114576, w378312, ?_⟩
  refine w883580.w178017.v090508.mono _ w467514 le_rfl ?_ le_rfl
  rw [w168498, w662413, hρ, ht]
  unfold w680706.w313817
  linarith [w804638]

end w920300.w636875.w909358
