module
public import P.M94630
public import P.M57371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466 w206857

theorem w507721 (hH : w416668) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (ch : Finset σ) (q' w856897 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (w856897 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
      (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)), w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.w726261 (Q j) (w.w300709 N J (w606825 ch X₁ E X'))
        (w.w124504 (w887499 sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.w726261 (Q j) (w.w300709 N J (w606825 ch X₁ E X')) ((w887499 sc g).toNNReal • w.w091211 ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' w856897 _ _ m Q A hQ w869645 hA w815254 w854262 X₁ E X' hU j
  classical
  obtain ⟨hY, w388665, w577635⟩ := w733925 hU
  set cc : ℝ≥0 := (w887499 sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, w131897 → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, w131897 → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (w856897 k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, w704569 (U k) (v908891 (X₁ k) (v908891 (E k) (X' k))) := fun k ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have w068575 : ∀ k, w704569 (R k) (v908891 (X₁ k) (v908891 (E k) (X' k))) := fun k ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have w768970 : ∀ k, w704569 (v908891 (X₁ k) (E k)) (v908891 (X₁ k) (v908891 (E k) (X' k))) := fun k ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have w969483 : w380137 U := w999363 hY hUY
  have w384496 : w380137 R := w999363 hY w068575
  have w603770 : w380137 fun k => v908891 (U k) (R k) := w999363 hY fun k => w810160 (hUY k) (w068575 k)
  have hPi : w380137 fun k => v908891 (X₁ k) (E k) := w999363 hY w768970
  have w107008 : ∀ k, Loc (v908891 (X₁ k) (v908891 (E k) (X' k))) := fun k => (w388665 k).1
  have w723382 : ∀ k, Loc (U k) := fun k => (w107008 k).w966344 (hUY k)
  have w428503 : ∀ k, Loc (R k) := fun k => (w107008 k).w966344 (w068575 k)
  have hPl : ∀ k, Loc (v908891 (X₁ k) (E k)) := fun k => (w107008 k).w966344 (w768970 k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (w856897 k.1 / Q j) ∧
      Indep (U k) (R k) ∧ w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) =
        w851296 w.A.tow058570 (U k) ⊞₂ w851296 w.A.tow058570 (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := w624858 hQ A hk
    rw [← w815254 k.1 hch] at hs
    have hD : NeZero (w856897 k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (w856897 k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have w976298 : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.w594112 k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := w333012 (w577635 k) (Q j) (w856897 k.1 / Q j) (Ω k.1) w976298 (hF.w594112 k.1) hs.1 hs.2
    have w094317 : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have w316332 : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (w856897 k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [w094317, w316332]; exact hi, ?_⟩
    rw [w094317, w316332, ← (w878789 hi).1]
    refine w715882 hf fun ω ω' h => ?_
    simp only [v908891, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have w417225 : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have w094317 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [w094317]
      exact w873154 _ (w428503 k)
  have w418712 : Indep (fun ω k => U k ω) (fun ω k => R k ω) := w428482 w603770 w969483 w384496 w417225
  have w776071 : ∀ k : σ × Fin N, k.1 ∈ ch → w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) =
      w851296 w.A.tow058570 (U k) ⊞₂ w851296 w.A.tow058570 (R k) := by
    intro k hk
    by_cases w976842 : k.1 ∈ A j
    · exact (hsplit k w976842).2.2
    · have w094317 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, w976842]
      have w316332 : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, w976842, hk]
      rw [w094317, w246748, w305512, w316332]
      refine w715882 (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [v908891, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [v908891, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have w951016 : ∀ (k : σ × Fin N) {Γ : Type} (V : w131897 → Γ), Loc V → w704569 V (v908891 (X₁ k) (v908891 (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • w851296 w.A.tow058570 V).v463997 = 0 ∧
        v050344 (v908891 (X₁ k) (v908891 (E k) (X' k))) (c • w851296 w.A.tow058570 V) := fun k Γ V hV w106164 c =>
    ⟨by rw [w560912.w064075, (w386961 hV).v463997, mul_zero],
      (w140289 _).1.smul _ _ ((w866599 hV).mono w106164)⟩
  have hcell : cc • w.w091211 ch X₁ E = w381257 Finset.univ (fun k => cc • w851296 w.A.tow058570 (U k)) ⊞₂
      w381257 Finset.univ (fun k => cc • w851296 w.A.tow058570 (R k)) := by
    obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) hPi
      (x := fun k => w851296 w.A.tow058570 (v908891 (X₁ k) (E k))) fun k => ⟨w386961 (hPl k), w866599 (hPl k)⟩
    unfold w178017.w091211
    rw [w883580.w024786, w482313 w209780 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => w209780.smul _ _ (hmem k),
      (w154686 hY (fun k => w951016 k _ (w723382 k) (hUY k) cc) fun k => w951016 k _ (w428503 k) (w068575 k) cc).1]
    refine w660159 fun k _ => ?_
    split_ifs with hk
    · rw [w776071 k hk, w658576]
    · have w976842 : k.1 ∉ A j := fun h => hk (hA j h)
      have w094317 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, w976842]
      have w316332 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, w976842, hk]
      rw [w094317, w316332, w246748, w246748, w903466.v171606, w305512]
  have w132038 : w.w124504 (w887499 sc g) Ω (Q j) (A j) X₁ E =
      w381257 Finset.univ (fun k => cc • w851296 w.A.tow058570 (U k)) := by
    obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) w969483
      (x := fun k => w851296 w.A.tow058570 (U k)) fun k => ⟨w386961 (w723382 k), w866599 (w723382 k)⟩
    have w094317 : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold w178017.w124504
    rw [w482313 w209780 (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← w094317 k hk]; exact w209780.smul _ _ (hmem k)]
    refine w660159 fun k _ => ?_
    split_ifs with hk
    · rw [← w094317 k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, w246748, w903466.v171606]
  rw [w051068 _ w969483 w723382, w051068 _ w384496 w428503] at hcell
  rw [w051068 _ w969483 w723382] at w132038
  have w815779 : ∀ k, w369767 (w606825 ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := w369767.w153800 (w388665 k) fun p : ZMod (w856897 k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((w856897 k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : w606825 ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((w856897 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [w606825, hk, add_assoc]
      rw [e]
      exact (w250976.1 h).1
    · have e : w606825 ch X₁ E X' k = X₁ k := funext fun ω => by simp [w606825, hk]
      rw [e]
      exact (w250976.1 (w388665 k)).1
  have hXY : ∀ k, w704569 (w606825 ch X₁ E X' k) (v908891 (X₁ k) (v908891 (E k) (X' k))) := fun k ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp only [w606825, h.1, h.2.1, h.2.2]
  set y := w.w300709 N J (w606825 ch X₁ E X') with hy
  have hy0 : y.v463997 = 0 := by
    rw [hy, w178017.w300709, w178017.v377735]
    exact w.w648343 _ _ fun k _ => (J k.1).mean _ (w815779 k)
  have w404670 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w813904 : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.w654594.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.w297860, hM.w687568]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.w247389
  have w320510 : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.w687568, hM.w297860, hM.w247389]
  have w921091 : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have w586463 : w704569 (R k) (v908891 (X₁ k) (E k)) := fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have w410287 : (w856897 k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ w813904
      have h3 := w854262 k.1 hk
      have h0 : (0 : ℝ) ≤ w856897 k.1 := Nat.cast_nonneg _
      calc (w856897 k.1 : ℝ) = w856897 k.1 * 1 * 1 := by ring
        _ ≤ w856897 k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have w190203 : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w143865 : (0 : ℝ) < w856897 k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (v908891 (X₁ k) (E k)) := w899499 (hPl k) w586463
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (w856897 k.1))) := w340130 (hPl k)
      _ = Real.log (q k.1) + Real.log (w856897 k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul w190203.ne' w143865.ne']
      _ ≤ z + z := add_le_add (hF.w221366 k.1) ((Real.log_le_log w143865 w410287).trans (hF.w221366 k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      w530770 y (w851296 w.A.tow058570 fun ω k => R k ω) := by
    have e1 : w851296 w.A.tow058570 (fun ω k => R k ω) =
        w381257 Finset.univ (fun k => (1 : ℝ≥0) • w851296 w.A.tow058570 (R k)) := by
      rw [w051068 _ w384496 w428503, one_smul]
    have w513829 : ∀ k : σ × Fin N, ((J k.1).Y (w606825 ch X₁ E X' k)).v463997 = 0 ∧
        v050344 (v908891 (X₁ k) (v908891 (E k) (X' k))) ((J k.1).Y (w606825 ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (w815779 k), ((J k.1).fix _ (w815779 k)).mono (hXY k)⟩
    rw [hy, e1, w178017.w300709, w178017.v377735, (w154686 hY w513829 fun k => w951016 k _ (w428503 k) (w068575 k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact w178017.w514595.w817524 w (J k.1) (w815779 k) (w428503 k) (w921091 k hk)
    · have w976842 : k.1 ∉ A j := fun h => hk (hA j h)
      have w316332 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, w976842, hk]
      rw [w316332, w246748, w087532]
      have := sc.w126749
      nlinarith
  have w846707 : 0 ≤ w887499 sc g := by
    unfold w887499
    have := g.w751549
    positivity
  have ht : w887499 sc g ≤ 2 * z * g.β := by
    unfold w887499
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.w804391 g.w751549.le
    have h2 := hM.w419725
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.w751549; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.w297860, g.w751549])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have w236722 : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.w654594.1.1 w236722.le
      rwa [inv_mul_cancel₀ w236722.ne'] at this
    have := sc.w126749
    nlinarith
  have hnum := w757702 w404670 (hM.w297860.trans hM.w687568) hM.w687568 hST sc.w126749.le he g.w751549.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have w336062 : Loc fun ω k => U k ω := w291336 w723382
  have w941451 : v050344 (fun ω k => U k ω) (cc • w851296 w.A.tow058570 fun ω k => U k ω) :=
    (w140289 _).1.smul _ _ (w866599 w336062)
  have hx0 : (cc • w851296 w.A.tow058570 fun ω k => U k ω).v463997 = 0 := by
    rw [w560912.w064075, (w386961 w336062).v463997, mul_zero]
  have key := w874693 hI (Q j) w418712.symm w941451 hx0 hy0 cc
  have w809102 : (cc : ℝ) = w887499 sc g := Real.coe_toNNReal _ w846707
  have w800715 : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * w530770 y (w851296 w.A.tow058570 fun ω k => R k ω) := by
    rw [w809102]
    have := mul_le_mul_of_nonneg_left hip w846707
    nlinarith
  unfold w178017.w726261
  rw [w132038, hcell]
  linarith

end w920300
