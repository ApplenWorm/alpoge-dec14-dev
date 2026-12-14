module
public import P.M26888
public import P.M91243
public import P.M37104
public import P.M71675
public import P.M29117
public import P.M31852
public import P.M05925
public import P.M90974
public import P.M81199
public import P.M16074
public import P.M72526

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w281717

theorem w453688 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (hc : 1 ≤ c) :
    100 ≤ w465045 ∧ 2 ≤ g.β ∧ 1 ≤ w998438 p ∧ w998438 p ≤ w465045 ∧ w465045⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.w509209
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith
  have w890153 : w465045 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ w857782 (by norm_num)
  have w815473 : (1 : ℝ) ≤ sc.T := w857782.trans w890153
  have hβ : sc.T ^ c ≤ g.β := K.w654594.1.2.2.2.1
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w815473 (by omega)
  have hP1 : (1 : ℝ) ≤ (w147085 p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : w852458 p ≤ Fintype.card w.D := by
    have h1 := (w219854 p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.tov166225.w182583
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.w890138, g.w551512.trans (by norm_num)⟩
  calc w998438 p = (w147085 p : ℝ) ^ (w852458 p - 1) := rfl
    _ ≤ (w147085 p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ w465045 := K.w534064

end w281717

theorem w665979 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      ∀ w398159 : K.w702867 w340002 a, (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * w465045 ^ 2 →
      K.v886155 (w340002 x) → K.v886155 (w340002 y) → (w340002 y : ℝ) * K.Γ ≤ w340002 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.v886155 (w340002 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (w564402 g (K.iA α₀) (w998438 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      w440013 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * w998438 p →
      hi * w998438 p ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 →
      w530770 (w.w420401 p (Λ.v749107 X))
               (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => w398159.2 (pos α))
                 fun α => X (pos α))) ≤
        w530770 (w.w420401 p (Λ.v749107 X))
          (w.w420401 p (K.U.w978769 (fun α => w340002 (Function.update pos α₀ y α)) (K.w858108 fun α => w398159.2 _)
            fun α => X (Function.update pos α₀ y α))) + w465045 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := w597779 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ w585771 w398159 hcard X hX w167635 x y lo hi hxy hσ w691213
    w475534 hhi w268958 w047883 w815355 pos hpos w910240 α₀ hα₀ hy lo' hi' w107372 w313416 w673282 w168975 hq
  obtain ⟨σ₀, _, _, w743383, _, _, w700772, _, _, N, _, w740071, _, C, _, _, S, hT, hC, hΦ, hu, hu', w512329, w430404, w797468, w096345,
    w012794, w836071, w710680⟩ := hB c hc cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ w585771 w398159 hcard X hX w167635 x y lo hi hxy hσ
    w691213 w475534 hhi w268958 w047883 w815355 pos hpos w910240 α₀ hα₀ hy lo' hi' w107372 w313416 w673282 w168975 hq
  obtain ⟨w879478, w117257, w146387, w869645, w704184, w458178, w387727⟩ := w281717.w453688 K (by omega)
  have w971163 : 0 ≤ lo := by linarith
  have w578035 : 2 ≤ hi := by linarith
  have w404670 : 0 < w465045 := by linarith
  have w307765 : 0 ≤ w998438 p := by linarith
  have hτ : S.E.w696289.τ = S.D.w696289.τ := w430404.trans w512329.symm
  have w354342 : 1 ≤ Real.exp g.η := Real.one_le_exp w458178.le
  have w125032 : Real.exp g.η ≤ w465045 :=
    (Real.exp_le_exp.mpr w387727).trans (by linarith [Real.exp_one_lt_d9])
  have w444516 : w465045 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have w814361 : 0 ≤ g.β := by linarith
  have w747798 : w998438 p * hi ≤ g.β * w465045 ^ 3 := by
    calc w998438 p * hi ≤ w465045 * (g.β * w465045 ^ 2) := mul_le_mul w869645 hhi (by linarith) w404670.le
      _ = g.β * w465045 ^ 3 := by ring
  set w174256 : ℝ≥0 := lo.toNNReal with w921463
  set HI : ℝ≥0 := (w998438 p * hi).toNNReal with w324961
  have w820497 : (w174256 : ℝ) = lo := Real.coe_toNNReal _ w971163
  have w521087 : (HI : ℝ) = w998438 p * hi := Real.coe_toNNReal _ (mul_nonneg w307765 (by linarith))
  have w316253 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, w521087, NNReal.coe_one]; nlinarith
  have w642599 : (w174256 : ℝ) ≤ g.β * S.w465045 ^ 2 := by rw [w820497, hT]; linarith
  have w513829 := S.w144202 hτ w174256 HI (by rw [w820497, w797468]) w642599 w316253
    (by rw [w521087, w096345]; exact le_mul_of_one_le_left (by linarith) w146387)
    (by rw [w521087]; exact w747798.trans (mul_le_mul_of_nonneg_left w444516 w814361))
  have w723954 := S.w126701 S.D.v932159 w174256 HI S.D.w125775 S.D.w117776 w513829 (by rw [w820497]; exact w691213) w642599 (by rw [w820497, w012794])
    (by rw [w820497, w836071]; exact w475534.trans (le_mul_of_one_le_left (by linarith) w354342)) w316253
    (by rw [w521087, w710680, mul_comm]; exact w168975)
    (by rw [w521087]; exact w747798.trans (mul_le_mul_of_nonneg_left w444516 w814361)) (by rw [w521087, hT]; exact w747798)
    (by rw [w521087, w820497, hC, mul_comm (w998438 p) hi]; exact_mod_cast hq)
  have hswap := S.w997512 hτ (by rw [hT]; exact w704184) w387727
    (by rw [w096345, w836071, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [w836071, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [w836071, hT]
      calc Real.exp g.η * hi ≤ w465045 * (g.β * w465045 ^ 2) := mul_le_mul w125032 hhi (by linarith) w404670.le
        _ = g.β * w465045 ^ 3 := by ring)
  have hcomm : w530770 S.D.v932159 S.E.v932159 = w530770 S.E.v932159 S.D.v932159 := by unfold w903466.w530770; rw [dist_comm]; ring
  have h2 := w636347 (w465045 := w465045) (by linarith)
  have key : w530770 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ w530770 (S.Φ S.D.c₀) (w.w420401 p S.u') + w465045 ^ (-30 : ℤ) := by
    rw [hT] at w723954 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem w931721 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      ∀ w398159 : K.w702867 w340002 a, (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * w465045 ^ 2 →
      K.v886155 (w340002 x) → K.v886155 (w340002 y) → (w340002 y : ℝ) * K.Γ ≤ w340002 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.v886155 (w340002 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (w564402 g (K.iA α₀) (w998438 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      w440013 (g := g) a x y 1 lo hi → lo ≤ lo' → w998438 p * hi ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * w998438 p →
      w530770 (w.w420401 p (Λ.v749107 X))
               (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => w398159.2 (pos α))
                 fun α => X (pos α))) ≤
        w530770 (w.w420401 p (Λ.v749107 X))
          (w.w420401 p (K.U.w978769 (fun α => w340002 (Function.update pos α₀ y α)) (K.w858108 fun α => w398159.2 _)
            fun α => X (Function.update pos α₀ y α))) + w465045 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := w454157 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ w585771 w398159 hcard X hX w167635 x y lo hi hxy hσ w691213
    w475534 hhi w268958 w047883 w815355 pos hpos w910240 α₀ hα₀ hy lo' hi' w107372 w313416 w483857 hq w168975
  obtain ⟨σ₀, _, _, w743383, _, _, w700772, _, _, N, _, w740071, _, C, _, _, S, hT, hC, hΦ, hu, hu', w512329, w430404, w797468, w096345,
    w012794, w836071, w710680, hQ⟩ := hB c hc cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ w585771 w398159 hcard X hX w167635 x y lo hi hxy hσ
    w691213 w475534 hhi w268958 w047883 w815355 pos hpos w910240 α₀ hα₀ hy lo' hi' w107372 w313416 w483857 hq w168975
  obtain ⟨w879478, w117257, w146387, w869645, w704184, w458178, w387727⟩ := w281717.w453688 K (by omega)
  have w971163 : 0 ≤ lo := by linarith
  have w384177 : 2 ≤ lo := by linarith
  have w404670 : 0 < w465045 := by linarith
  have w307765 : 0 ≤ w998438 p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr w458178.le)
  have w284416 : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.w551512]
  have w444516 : w465045 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have w814361 : 0 ≤ g.β := by linarith
  have w747798 : w998438 p * hi ≤ g.β * w465045 ^ 3 := by
    calc w998438 p * hi ≤ w465045 * (g.β * w465045 ^ 2) := mul_le_mul w869645 hhi (by linarith) w404670.le
      _ = g.β * w465045 ^ 3 := by ring
  set w174256 : ℝ≥0 := lo.toNNReal with w921463
  have w820497 : (w174256 : ℝ) = lo := Real.coe_toNNReal _ w971163
  have w642599 : (w174256 : ℝ) ≤ g.β * S.w465045 ^ 2 := by rw [w820497, hT]; linarith
  have w513829 := S.w848873 w512329 hQ w174256 (by rw [w820497, w797468]) w642599 (by rw [w096345]; linarith)
  rw [w096345] at w513829
  set HI : ℝ≥0 := (w998438 p * hi).toNNReal with w324961
  have w521087 : (HI : ℝ) = w998438 p * hi := Real.coe_toNNReal _ (mul_nonneg w307765 (by linarith))
  have w316253 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, w521087, NNReal.coe_one]; nlinarith
  have w425588 : Real.exp (-g.η) * lo * w998438 p ≤ w998438 p * hi := by
    calc Real.exp (-g.η) * lo * w998438 p ≤ 1 * hi * w998438 p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem w475534 w971163 zero_le_one) w307765
      _ = w998438 p * hi := by ring
  have w723954 := S.w126701 S.w079477 w174256 HI S.D.w125775 S.D.w117776 w513829 (by rw [w820497]; exact w691213) w642599 (by rw [w820497, w012794])
    (by rw [w820497, w836071]; exact w483857) w316253
    (by rw [w521087, w710680]; exact w168975.trans w425588)
    (by rw [w521087]; exact w747798.trans (mul_le_mul_of_nonneg_left w444516 w814361)) (by rw [w521087, hT]; exact w747798)
    (by rw [w521087, w820497, hC]; exact_mod_cast hq)
  have hswap := S.w476781 w512329 hQ (by rw [hT]; exact w704184) w387727 (by rw [w710680, w797468]; exact w168975)
    (by
      rw [w797468]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 w146387)
    (by
      rw [w797468, hT]
      calc Real.exp (-g.η) * lo * w998438 p ≤ 1 * (g.β * w465045 ^ 2) * w465045 :=
            mul_le_mul (mul_le_mul hem (w475534.trans hhi) w971163 zero_le_one) w869645 w307765 (by positivity)
        _ = g.β * w465045 ^ 3 := by ring)
  have hcomm : w530770 (w.w420401 p S.u') (S.Φ S.D.c₀) = w530770 (S.Φ S.D.c₀) (w.w420401 p S.u') := by
    unfold w903466.w530770; rw [dist_comm]; ring
  have h2 := w636347 (w465045 := w465045) (by linarith)
  have key : w530770 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ w530770 (S.Φ S.D.c₀) (w.w420401 p S.u') + w465045 ^ (-30 : ℤ) := by
    rw [hT] at w723954 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end w883580.Field.v690086.w993584
