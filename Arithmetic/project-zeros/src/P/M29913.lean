module
public import P.M63071
public import P.M05345
public import P.M60352
import P.M67785
import P.M63204
import P.M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter


private theorem w043525 {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · exact fun c hc => by simpa using hc
    · exact fun b hb => by simpa using hb
    · exact fun c _ => by simp
    · exact fun b _ => by simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ v := by
        rw [Nat.card_Ico]
        omega

private theorem w710974 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (w573381 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · exact fun x hx => by simpa using hx
    · exact fun x hx => by simpa using hx
    · exact fun x _ => by simp
    · exact fun x _ => by simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, w573381]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (w043525 (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem w101127 {κ m N N₁ : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} (D : w536022 κ m → ZMod N₁) :
    Function.Bijective fun x : w799124 𝓔 N => w137588 (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem w090403 {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (w536022 κ m → ℤ)}
    (x : w799124 𝓔 N) (d : w536022 κ m → ZMod Q) (d₁ : w536022 κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    w137588 (N₁ := Q) (w137588 (N₁ := N₁) x d₁) d =
      w137588 (N₁ := Q) x (fun α => w648824.w549808 Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have w573381 : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [w137588, w961946, w648824.w549808]
  rw [w573381]
  push_cast
  ring

open Classical in
private theorem w084408 {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (w536022 κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁) =>
        w137588 (N₁ := Q) (w137588 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          w137588 (N₁ := Q) p.1 (fun α => w648824.w549808 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (w799124 𝓔 N) * Fintype.card (w536022 κ m → ZMod Q) *
        Fintype.card (w536022 κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : w536022 κ m → Finset (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁)) :=
    fun β => w710974
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : w536022 κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁) => p.2.1 β)
      (fun p : w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have w946336 : Fintype.card (w536022 κ m) = κ * (m + 1) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (w799124 𝓔 N) : ℝ) * Fintype.card (w536022 κ m → ZMod Q) *
      Fintype.card (w536022 κ m → ZMod N₁) =
      (Fintype.card (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : w536022 κ m, N₁ * Fintype.card (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, w946336, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁) =>
        w137588 (N₁ := Q) (w137588 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          w137588 (N₁ := Q) p.1 (fun α => w648824.w549808 Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra w713276
    simp only [not_exists, not_le] at w713276
    exact hp (w090403 p.1 p.2.1 p.2.2 w713276)
  have w137697 : (Q : ℝ) * ((Finset.univ.filter
        fun p : w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁) =>
          w137588 (N₁ := Q) (w137588 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            w137588 (N₁ := Q) p.1 (fun α => w648824.w549808 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have w493388 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (w799124 𝓔 N × (w536022 κ m → ZMod Q) × (w536022 κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := w137697
    _ ≤ _ := w493388
    _ = _ := by ring

private theorem w025379 (g : w566519) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    ∑ i' ∈ s, c i' * (g.w158275 i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have w220495 : ∀ i', c i' * (g.w158275 i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.w158275 i' := fun h' => Set.disjoint_left.mp (g.w706957 h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => w220495 i'), Finset.sum_ite_eq]

private theorem w790558 (g : w566519) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.w158275 i) : ∑ i' ∈ s, c i' * (g.w158275 i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem w773294 (g : w566519) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.w158275 i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.w158275 i := by
  by_contra w713276
  push Not at w713276
  exact h (w790558 g s c w713276)

private theorem w988955 (g : w566519) {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) (j : ℕ) (μ : ℝ) :
    w715442 g i₀ kl w202795 α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.w158275 i).indicator 1 μ := rfl

private theorem w692244 {κ m : ℕ} (i₀ i : ℕ) (α : w536022 κ m) (j : ℕ) :
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
  split_ifs
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h5 : (0 : ℝ≥0) < 5 * m := by positivity
      rw [div_le_one h5]
      have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
      exact this.trans (le_mul_of_one_le_left zero_le (by norm_num))
  · exact le_rfl
  · exact zero_le

private theorem w665534 {g : w566519} {i₀ kl w202795 κ m : ℕ} (hK : i₀ + w202795 ≤ g.K) (α : w536022 κ m) :
    w883580.w849085 m (w715442 g i₀ kl w202795 α) ∧ g.w616240 (w715442 g i₀ kl w202795 α) ∧ (∀ j μ, w715442 g i₀ kl w202795 α j μ ≤ 1) ∧
      (∀ j μ, w715442 g i₀ kl w202795 α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i) := by
  have hle : ∀ j μ, w715442 g i₀ kl w202795 α j μ ≤ 1 := by
    intro j μ
    rw [w988955]
    by_cases h : ∃ i, μ ∈ g.w158275 i
    · obtain ⟨i, hi⟩ := h
      rw [w025379 g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)
      · simp only [hs, ↓reduceIte]
        exact w692244 i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [w790558 g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold w715442
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [w988955, w988955]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [w988955]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [w988955, w988955, w025379 g _ _ hμ, w025379 g _ _ hμ']
  · rw [w988955]
    refine w790558 g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [w988955] at h
    exact w773294 g _ _ h

private theorem w112375 {g : w566519} {i₀ kl w202795 m : ℕ} (hK : i₀ + w202795 ≤ g.K) (row : ℕ) :
    w883580.w849085 m (w958551 g i₀ kl w202795 m m row) ∧ g.w616240 (w958551 g i₀ kl w202795 m m row) ∧
      (∀ j μ, w958551 g i₀ kl w202795 m m row j μ ≤ 1) ∧
      (∀ j μ, w958551 g i₀ kl w202795 m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i) := by
  obtain ⟨h1, h2, h3⟩ := w002319 (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, w254759⟩ := w036835 (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases w254759 j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : w298231 g i₀ kl w202795 m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold w298231 at hs
    obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply w713276
    split_ifs <;> simp [hμ]

private theorem w942760 {T : ℝ} (hT : 100 ≤ T)
    (w080981 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (w307765 : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with w730890
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w400209 : 1 ≤ E := Real.one_le_exp (by positivity)
  have w076856 : 0 < E := Real.exp_pos _
  have w154330 : 0 ≤ Real.log T := Real.log_nonneg w857782
  have w015511 : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr w307765)]
    exact Real.exp_le_exp.mpr hQ
  have w957931 : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have w787238 : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have w972073 : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le w400209 (one_le_pow₀ w857782)
  set Q' := ⌈E * T ^ 10⌉₊ with w233936
  set Q₂ := ⌊E * T ^ 21⌋₊ with w129966
  have w187145 : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have w110849 : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have w900818 : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have w941211 : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have w409268 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) w187145
  have w424931 : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right w110849.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos w404670 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [w972073]
      nlinarith
    linarith
  have w173544 : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have w825354 : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right w409268.le (by linarith)
    linarith
  have w138262 : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul w076856.ne' (by positivity), w138262, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) w187145
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log w173544 w941211
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul w076856.ne' (by positivity), w138262, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := w080981
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log w409268 w825354
  exact ⟨Q', Q₂, by exact_mod_cast w409268, by exact_mod_cast w173544,
    (mul_le_mul_of_nonneg_right w015511 (by positivity)).trans w187145, w424931, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem w741902 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {g : w566519} {κ m N Q N₁ i₀ kl w202795 : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (w536022 κ m → ℤ)} {ξ : w889322 w (w799124 𝓔 N)} {δ S Λ e τ : ℝ},
    w648824.w841544 sc → m ≤ sc.n → i₀ + w202795 ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    w332475 w sc g i₀ kl w202795 m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : w536022 κ m, w551197 w sc Q (w958551 g i₀ kl w202795 m m α.2))
      (ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 α)),
    (∀ α, w648824.w464626 (ζ₁ α)) → (∀ α, w648824.w464626 (ζ α)) →
    Le (w137588 (𝓔 := 𝓔) (N₁ := Q)) ξ (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ₁ α).tow889322)) δ →
    v477383.v974137 ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) ξ (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
      (2 * δ + 2 * (5 * m * (w648824.v670591 sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * w001460 τ S) := by
  obtain ⟨c₀, hc₀⟩ := w648824.w504714
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl w202795 _ _ _ 𝓔 ξ δ S Λ e τ w889606 _ hK w080981 hsup w068227 w119461 ζ₁ ζ hζ₁ hζ h₁ hM
    w242663 hτ₁ hτ
  obtain ⟨Q', Q₂, w970897, w201064, hQQ', w825354, w888618, w168975, w778875, w137647⟩ :=
    w942760 sc.w487912 w080981 (NeZero.pos Q) w119461
  have : NeZero Q' := ⟨w970897.ne'⟩
  have : NeZero Q₂ := ⟨w201064.ne'⟩
  have hper : ∀ α : w536022 κ m, Le (w648824.w549808 Q N₁) (ζ₁ α).tow889322 (ζ α).tow889322 (w648824.v670591 sc 2) := by
    intro α
    obtain ⟨w350689, w158765, w773225, ha4⟩ := w112375 (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, w924906, w604278⟩ := w665534 (kl := kl) hK α
    have w873088 := hsup _ w350689 w158765 w773225 ha4
    have w773264 := hsup _ hb1 hb2 w924906 w604278
    exact hc₀ (w248162 α) (w873088.1 Q' w888618 w168975).some (w773264.1 Q' w888618 w168975).some
      (w873088.1 Q₂ w778875 w137647).some (hζ₁ α) (hζ α) w068227 hQQ' w825354 w137647 w168975 w889606
  have hpi : Le (fun (a : w536022 κ m → ZMod Q) (d : w536022 κ m → ZMod N₁) α => w648824.w549808 Q N₁ (a α) (d α))
      (w889322.v361912 fun α => (ζ₁ α).tow889322) (w889322.v361912 fun α => (ζ α).tow889322)
      (Real.sqrt (∑ _α : w536022 κ m, w648824.v670591 sc 2 ^ 2)) :=
    v477383.w361091 (act := fun _ => w648824.w549808 Q N₁) hper
  have hch : Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : w536022 κ m, w648824.v670591 sc 2 ^ 2)) + e +
        Λ * w001460 τ S) :=
    v477383.w544287 (act := fun x d => w137588 (N₁ := Q) x d)
      (w840240 := fun (a : w536022 κ m → ZMod Q) (d : w536022 κ m → ZMod N₁) α => w648824.w549808 Q N₁ (a α) (d α))
      (w647265 := fun x d => w137588 (N₁ := N₁) x d) h₁ (v477383.w196144 hpi (5 * m : ℝ≥0)) (fun D => w101127 (N := N) (𝓔 := 𝓔) D)
      w242663 hτ₁ (by convert w084408 (N := N) 𝓔 hτ) hM
  have w946336 : Fintype.card (w536022 κ m) = κ * (m + 1) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have w032394 : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : w536022 κ m, w648824.v670591 sc 2 ^ 2) =
      5 * m * (w648824.v670591 sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ w648824.v670591 sc 2 := Real.rpow_nonneg (by linarith [sc.w487912]) _
    rw [Finset.sum_const, Finset.card_univ, w946336, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [w032394] at hch
  exact hch

end w920300.v193216.w058697
