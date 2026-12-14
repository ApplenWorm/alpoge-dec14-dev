import P.M89658
import P.M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

namespace w240415

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem w623317 {l : ι} (hτ : τ l ≤ 1) : v153280 K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem w041768 {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ v153280 K τ l ∧ v153280 K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ v153280 K τ l ∧
      v153280 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, w623317 hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem w694548 (l : ι) : ∃ c, v153280 K τ l = c + 1 := ⟨_, rfl⟩

theorem w166245 (β : w036615 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    w473205 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem w609634 {β β' : w036615 dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    w473205 K dep β i = w473205 K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [w473205, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [w473205] at h
  | _ + 1, 0, _, _, h => by simp [w473205] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [w166245 β (Nat.le_of_succ_le_succ hi),
        w166245 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem w523178 (β β' : w036615 dep) : ∀ i, w473205 K dep β i ≠ .inr (β', true)
  | 0 => by simp [w473205]
  | _ + 1 => by simp [w473205]

theorem w746967 (β : w036615 dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → v115716 K dep (w473205 K dep β i) =
    K.w085161 + i * K.L
  | 0, _ => by simp [w473205, v115716]
  | i + 1, hi => by
    rw [w166245 β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem w494056 (hτ : ∀ l, τ l ≤ 1) (β : w036615 dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ v153280 K τ (G.w036615.v153197 β) → w656684 K dep τ (w473205 K dep β i, j) =
        w544844 (G.w036615.v879376 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [w166245 β (Nat.le_of_succ_le_succ (hi.trans (w623317 (hτ _))))]
    exact if_pos hi

theorem w846700 (hτ : ∀ l, τ l ≤ 1) (β : w036615 dep) (j : Fin n) :
    v604374 K dep τ (v929462 K dep τ (β, false), j) = w544844 (G.w036615.v879376 β) (v153280 K τ (G.w036615.v153197 β)) j := by
  obtain ⟨c, hc⟩ := w694548 (K := K) (τ := τ) (G.w036615.v153197 β)
  have w645461 : c ≤ K.Q ^ 13 := by
    have := w623317 (K := K) (hτ (G.w036615.v153197 β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show v604374 K dep τ (w473205 K dep β (v153280 K τ (G.w036615.v153197 β)), j) = _
  rw [hc, w166245 β w645461]
  exact if_pos hc.ge

theorem w854677 {o : ℕ} (ho : o < n) (i : ℕ) : (w544844 (n := n) o i : Fin n → ℝ≥0) =
    w152791 ⟨o, ho⟩ i := by
  funext j
  unfold w544844 w152791
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem w711320 (hS : v088177 K dep τ) (β : w036615 dep) (i : ℕ) :
    w004246 (w544844 (n := n) (G.w036615.v879376 β) (i + 1)) (w544844 (G.w036615.v879376 β) i) := by
  have ho : G.w036615.v879376 β < n := lt_of_lt_of_le β.2 (hS.w559634 (G.w036615.v153197 β)).2
  rw [w854677 ho, w854677 ho]
  exact w864363 _ i

theorem w290955 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (v929462 K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change w473205 K dep β (v153280 K τ (G.w036615.v153197 β)) = w473205 K dep β' (v153280 K τ (G.w036615.v153197 β')) at h
    rw [(w609634 (w623317 (hτ _)) (w623317 (hτ _)) h).1]
  · exact absurd h (w523178 (K := K) β β' (v153280 K τ (G.w036615.v153197 β)))
  · exact absurd h.symm (w523178 (K := K) β' β (v153280 K τ (G.w036615.v153197 β')))
  · change (Sum.inr (β, true) : w529675 K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem w331885 (ω : ι → ℝ≥0) :
    (∀ α j, w767357 K dep τ ω (v929462 K dep τ α, j) = w456816 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (v929462 K dep τ) → w767357 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := w694548 (K := K) (τ := τ) (G.w036615.v153197 β)
      show w767357 K dep τ ω (w473205 K dep β (v153280 K τ (G.w036615.v153197 β)), j) = w456816 K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := v929462 K dep τ) (β, true))).elim

theorem w125234 (hN : K.w306008) (hS : v088177 K dep τ) :
    Fintype.card (w529675 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (w001217 K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (w536022 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.w695891 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (w036615 dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (w036615 dep) * 2 ≤ Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (w036615 dep) * (K.Q ^ 13 + 1) + Fintype.card (w036615 dep) * 2 =
      Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) := by ring
  simp only [w529675, w001217, w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem w154134 (o i : ℕ) (j : Fin n) : (w544844 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold w544844
  split_ifs <;> simp

theorem w804272 (o i : ℕ) : ∑ j : Fin n, (w544844 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (w544844 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => w154134 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem w716818 (hN : K.w306008) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (w544844 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := w804272 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.w719420
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.v321964 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.v523752 13
  linarith

theorem w349137 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w893884 (hN : K.w306008) (y : w001217 K dep) : ∑ j, (w959806 K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 y.1)
  · simp only [w959806, if_pos hc]
    exact w716818 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [w959806, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem w128626 (hN : K.w306008) : ∀ x : w529675 K dep, ∑ j, (w656684 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => w893884 hN y
  | .inr (β, false) => w716818 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem w729399 (hN : K.w306008) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : w536022 dep, ∑ j, (w456816 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · simp only [w456816, if_pos hc]
      exact w716818 hN (w623317 (hτ _))
    · simp only [w456816, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem v582706 (hN : K.w306008) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.w311877]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem w682772 (hN : K.w306008) (hS : v088177 K dep τ) : w240415 K dep τ where
  w825512 _ := w041768 (hS.tau _)
  w917227 _ _ _ _ hi hi' h := w609634 hi hi' h
  w799081 β β' i := w523178 β β' i
  w077677 x := w166245 x.1 (Nat.le_of_lt_succ x.2.2)
  w839370 β i hi := w746967 β i hi
  w711915 β i j hi := w494056 hS.tau β i j hi
  w005769 β j := w846700 hS.tau β j
  w903596 β i := w711320 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change v190655.int (w473205 K dep β (v153280 K τ (G.w036615.v153197 β))) = false
      cases v153280 K τ (G.w036615.v153197 β) <;> rfl
    | (_, true) => rfl⟩
  w999859 := w290955 hS.tau
  w806920 ω := w331885 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := w125234 hN hS
    have w147580 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.w118401])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans w147580, h2.trans w147580, h3.trans w147580⟩
  size x := by
    have hzs := hN.w846178
    have w513829 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.w705503.le (hN.w654653 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.w846178.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.w922789 ≤ K.w085161 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.w922789 ≤ K.w085161 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.w848826.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.w085161 = K.w085161 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, w194011⟩ := w125234 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (w349137 _ _ (w893884 hN)).trans (v582706 hN hY)
    · exact (w349137 _ _ (w128626 hN)).trans (v582706 hN hI)
    · exact (w349137 _ _ (w729399 hN hS.tau ω)).trans (v582706 hN w194011)

end w240415

theorem w579321 : w125402 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact w240415.w682772 hN hS

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915)
open w439130.G (w036615 w536022)

private theorem w958654 {L : Type*} [w694147 L] (c : ℝ≥0) (x : w560912 L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [w903466.v720974, w560912.w767154]
    simp
  · rw [w560912.w927538 hc, zero_div]
    exact h

private theorem w254495 {L : Type*} [w694147 L] (x y : w560912 L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := w560912.w486757 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem w549215 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem w863740 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : w036615 dep → ℝ≥0) (c : w036615 dep) (s : Finset (w036615 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, w517334⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem w218501 {A : v166225} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : v479324 A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → v936915}
    {w : w536022 dep → 𝒜 → A.v129527} (hR : w545644 K F w) (hfr : ∀ P, w999350 P w) (x : w036615 dep → A.M.F)
    (r : w036615 dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.w765278 F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (w036615 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.w765278 F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (w036615 dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [w560912.w767154]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.w765278 F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [w863740 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact w254495 _ _ (w958654 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem w838534 {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : w036615 dep → ℝ≥0) (α : w536022 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (w549215 n (G.w036615.v879376 α.1))
  obtain ⟨β, w517334⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem w669479 : w527976 := by
  intro w522687 w850199 w806775 w889512 w676694 w400779 A n ι _ _ K dep τ a hN hS V t ht
  have w333706 := w850199 K dep τ hN hS
  have hR : w545644 K a.F (K.w581994 (w536022 dep)) := w806775 K hN a.F (K.w581994 (w536022 dep))
  have hw : ∀ P, w999350 P (K.w581994 (w536022 dep)) := ((w889512 K).1 (w536022 dep)).frame
  have w194011 : Fintype.card (w536022 dep) ≤ K.Q ^ 15 := w333706.card.2.2
  have w149162 : Fintype.card (w036615 dep) ≤ K.Q ^ 15 := by
    have h := w194011
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with w902749
  have hN1 : 1 ≤ N := hN.w078410 20
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have w652099 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.w695891 (i := 20) (j := 21) (by norm_num)
    omega
  have w588109 : (Fintype.card (w036615 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (w036615 dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.w695891 (i := 15) (j := 16) (by norm_num)
      have := hN.w078410 15
      omega
    calc (Fintype.card (w036615 dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ w652099
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num)
  have w755268 : Fintype.card (w036615 dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (w588109.trans (Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num)))
  let r : w036615 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right w128625.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.w485201 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, w424931⟩ := w218501 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.w485201 60) (hN.w317451 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact w755268)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep 0 t) (V.x 0 t) (K.w485201 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have w374197 := hR.smul _ _ _ _ _ N hxt
    have w002935 : K.S.w889322 a.F ((10 : ℕ) * K.π) :=
      ((w676694 K hN).2 a.F a.w975828 a.w024166 w194011).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (w400779 K hN a.F _ _ _ _ _ _ _ _ _ _ _ w002935 w374197 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (w522687 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : w536022 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (w838534 N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast w194011
    set u := K.w485201 10 with hu
    have hu1 : 1 ≤ u := hN.w829988 (by norm_num)
    have w605702 : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.w576254 (a := 10) (i := 0) (j := 10) rfl, v479324.w306008.w962076]
    have w291961 : w113447 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : w113447 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.w086607
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : w536022 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [w605702]
        have hQ := hN.w955518
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have w767858 : (N : ℝ) * K.w485201 60 = K.w485201 40 := by
      rw [w902749, Nat.cast_pow]
      exact hN.w576254 (a := 20) rfl
    have w248087 : (K.Q : ℝ) ^ 15 * K.w485201 40 = K.w485201 25 := hN.w576254 (a := 15) rfl
    have w559366 : (Fintype.card (w036615 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast w149162
    have hE : ((Finset.univ : Finset (w036615 dep)).card : ℝ) * (N * K.w485201 60 + 1) ≤
        K.w485201 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, w767858, ← w248087]
      have := mul_le_mul_of_nonneg_right w559366 (by linarith [hN.w317451 40] : (0 : ℝ) ≤ K.w485201 40 + 1)
      linarith
    have w560937 : K.w485201 40 ≤ u := hN.w841343 (by norm_num)
    have w429335 : K.w485201 25 ≤ u := hN.w841343 (by norm_num)
    have w598816 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.v523752 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.w189020 (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.w189020 (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have w348618 : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) w598816
      have w598814 : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          w113447 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.w485201 60 + ((Finset.univ : Finset (w036615 dep)).card : ℝ) * (N * K.w485201 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [w767858] at w598814
      rw [w767858] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ w128625]
    have w751008 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [w902749, Nat.cast_pow]
    rw [w751008]
    exact w348618
  ·
    refine w958654 _ _ (w424931 S fun b _ => ?_)
    have h := hS' b
    have w107972 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.w499190 0 (Pi.single b 1) 0) := by
      change A.w362792 (a.mv 0) _ = _
      rw [a.w396783]
      exact A.v089970.one Unit _
    rw [w107972] at h
    have hl : (0 : ℝ) ≤ (V.w499190 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.w247121 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end w439130.w906888.w682013.v992012

end

end
