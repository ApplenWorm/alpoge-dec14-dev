module

public import P.M83083
public import P.M36801
public import P.M16121
public import P.M96623

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w373203 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ δ : ℝ,
    (∀ F : E.w168529, E.w328791 F.m F.r δ (E.w740982 F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.w017481 (E.S.v885041 (E.v911147 F.σ F.r F.X.w110366))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : w556548 L) (X : w131897 → w778835 E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.w646443 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.w368455 i)) →
      E.w323743 m (E.w740982 v) q → E.w328791 m r δ (E.w740982 v) → E.v886155 m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.w348346 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.w740982 v) q X) (E.S.v885041 (E.v911147 σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := w524640.w921948 (L := L)
  obtain ⟨w335936, hM⟩ := w947462.w798718 (L := L) k
  refine ⟨max (max cS w335936) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' w593262 w330255 w544743 hi w634888 w040943 w401600 w327511 w192066
    w752513 w363919 w918993 w930558 w077494 hX => ?_⟩
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w643445 := E.w654594.1.2
  have w195375 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ w857782) w643445.2.2.1
  have w814361 : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one w195375
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.v911147 σ 0 X = 0 := by simp [w541013.v911147]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [w379801.v885041, w379801.b, w877358.w016002, w877358.w206923]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg w814361 (inv_nonneg.mpr (pow_nonneg w019127.le k))
    linarith
  obtain ⟨S, hP, w202142, hr, w480260, w490497, w671926, w571670, w128235, hAU, w291150, w310109, hUle, w208711, w112431, htop, w576908⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 w593262 w330255 w544743
      w363919.2.2.2.2 w930558 w077494
  obtain ⟨Lt, w788170⟩ := w381602.w612520 S w480260 X hX
  let F : E.w168529 :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, w562341 := hm1,
      w206267 := hmm', r_le := w593262, w713121 := w330255, w881334 := w544743, w431157 := hi, w208730 := w634888, w364546 := w040943,
      w871329 := w401600, w069606 := w327511, w228776 := w192066, w429338 := w752513, w451127 := hP, w167659 := w202142, r_eq := hr,
      w988617 := ⟨w363919.1, w363919.2.1, w363919.2.2.1, w363919.2.2.2.1, w671926⟩,
      w687428 := ⟨w363919.1, w363919.2.1, w363919.2.2.1, w363919.2.2.2.1, w571670⟩,
      adm := w128235, w243707 := hAU, side := w291150, w359644 := w310109, w185369 := hUle, w883062 := w208711, w851727 := w112431,
      top_le := htop, w535265 := w576908 }
  have w617340 := hF F w918993
  have w911548 : w369767 Lt.w110366 := (w250976.mp Lt.w405995).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.w982104
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.w229224 := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ w081952 (by omega)) h
  have w352372 : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) w195375
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.w229224 := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans w643445.2.2.2.1)
  have w053036 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [w541013.Υ]
  have w206306 : (1 : ℝ) ≤ E.sc.lo := w857782.trans w352372
  have w336608 : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [w053036]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans w352372)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.w512968
  have w747623 : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [w053036]; exact w206306.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.w512968)
  have hpr : v780494 (fun o => E.w.w623945 1 X o ≠ E.w.w623945 1 Lt.w110366 o) ≤ (E.Υ : ℝ)⁻¹ := by
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w477370 : (q : ℝ) ≤ S.Ω := by exact_mod_cast w480260
    have w286259 : (0 : ℝ) < S.Ω := lt_of_lt_of_le w190203 w477370
    have w910240 : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast w930558.2.1
    calc v780494 (fun o => E.w.w623945 1 X o ≠ E.w.w623945 1 Lt.w110366 o)
        ≤ v780494 (fun o => ∃ j, (Lt.w110366 o j).val ≠ (X o j).val) := by
          refine v724198.w344807 fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [w883580.Field.v690086.w178017.w623945, w883580.Field.w136914]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := w788170
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have w895930 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ w286259 (by positivity)]
          have := mul_le_mul w336608 (w910240.trans w477370) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have w895930 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have w280692 : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have w399197 := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.w740982 v) σ X Lt.w110366
    w363919 F.w687428 hX w911548 (le_trans (by exact_mod_cast w593262) w330255) w634888 w040943 w401600 hpr
  have w806963 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg w019127.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]
      linarith [E.w472339]
    nlinarith
  have hab := (abs_le.mp w399197).1
  have w073504 : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left w806963 w814361
  change E.w348346 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.w293067 (E.w740982 v) S.Ω Lt.w110366) (E.S.v885041 (E.v911147 σ r Lt.w110366)) at w617340
  linarith

end w920300.w541013

end
