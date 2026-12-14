import P.M89658
import P.M40766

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

theorem w433826 (hN : K.w306008) {i : ℕ} (h : 2 * K.x ≤ i * K.L) : K.r₀ ≤ i :=
  Nat.ceil_le.2 ((div_le_iff₀ hN.w848826).2 h)

theorem v930255 (hN : K.w306008) (hτ : ∀ l, τ l ≤ 1) (l : ι) : top K τ l ≤ K.Q ^ 13 + 1 := by
  refine max_le (w623317 (hτ l)) ((w433826 hN ?_).trans (Nat.le_succ _))
  rw [v479324.L, Nat.cast_pow, mul_div_cancel₀ _ (hN.w654653 13).ne']
  linarith [hN.flat.2, hN.w846178.2.2.2.2.2]

theorem w929864 (l : ι) : ∃ c, top K τ l = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'

theorem w068554 (β : w036615 dep) : v929462 K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ := w929864 (K := K) (τ := τ) (G.w036615.v153197 β)
  show w473205 K dep τ β (top K τ (G.w036615.v153197 β)) = _
  rw [hc, w473205, hc, Nat.sub_self]
  rfl

theorem w523178 (β β' : w036615 dep) : ∀ i, w473205 K dep τ β i ≠ .inr (β', true)
  | 0 => by simp [w473205]
  | _ + 1 => by simp [w473205]

section
variable (hT : ∀ l, top K τ l ≤ K.Q ^ 13 + 1)
include hT

theorem w166245 (β : w036615 dep) (i : ℕ) :
    w473205 K dep τ β (i + 1) = .inl (β, ⟨top K τ (G.w036615.v153197 β) - (i + 1), by have := hT (G.w036615.v153197 β); omega⟩) :=
  congrArg (fun k => Sum.inl (β, k)) (Fin.ext (Nat.mod_eq_of_lt (by have := hT (G.w036615.v153197 β); omega)))

theorem w149290 {β : w036615 dep} {x : w001217 K dep} : ∀ {i : ℕ}, i ≤ top K τ (G.w036615.v153197 β) → w473205 K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.w036615.v153197 β)
  | 0, _, h => by simp [w473205] at h
  | i + 1, hi, h => by
    obtain rfl := Sum.inl_injective ((w166245 hT β i).symm.trans h)
    exact ⟨rfl, Nat.succ_pos _, Nat.add_sub_cancel' hi⟩

theorem w609634 {β β' : w036615 dep} : ∀ {i i' : ℕ}, i ≤ top K τ (G.w036615.v153197 β) → i' ≤ top K τ (G.w036615.v153197 β') →
    w473205 K dep τ β i = w473205 K dep τ β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [w473205, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | _ + 1, 0, _, _, h => by simp [w473205] at h
  | i, i' + 1, hi, hi', h => by
    obtain ⟨rfl, -, e⟩ := w149290 hT hi (h.trans (w166245 hT β' i'))
    exact ⟨rfl, by dsimp only at e; omega⟩

theorem w746967 (β : w036615 dep) : ∀ i, i ≤ top K τ (G.w036615.v153197 β) → v115716 K dep τ (w473205 K dep τ β i) = K.w085161 + i * K.L
  | 0, _ => by simp [w473205, v115716]
  | i + 1, hi => by
    rw [w166245 hT β i]
    simp only [v115716, Nat.sub_sub_self hi]

theorem w494056 (β : w036615 dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ top K τ (G.w036615.v153197 β) → w656684 K dep τ (w473205 K dep τ β i, j) = w544844 (G.w036615.v879376 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [w166245 hT β i]
    simp only [w656684, w959806, Nat.sub_sub_self hi]
    exact if_pos (by omega)

end

theorem w846700 (β : w036615 dep) (j : Fin n) :
    v604374 K dep τ (v929462 K dep τ (β, false), j) = w544844 (G.w036615.v879376 β) (top K τ (G.w036615.v153197 β)) j := by
  rw [w068554]
  exact if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))

theorem w854677 {o : ℕ} (ho : o < n) (i : ℕ) : (w544844 (n := n) o i : Fin n → ℝ≥0) = w152791 ⟨o, ho⟩ i := by
  funext j
  unfold w544844 w152791
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem w711320 (hS : v088177 K dep τ) (β : w036615 dep) (i : ℕ) :
    w004246 (w544844 (n := n) (G.w036615.v879376 β) (i + 1)) (w544844 (G.w036615.v879376 β) i) := by
  have ho : G.w036615.v879376 β < n := lt_of_lt_of_le β.2 (hS.w559634 (G.w036615.v153197 β)).2
  rw [w854677 ho, w854677 ho]
  exact w864363 _ i

theorem w290955 : Function.Injective (v929462 K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [w068554, w068554] at h
    exact congrArg (·, false) (congrArg Prod.fst (Sum.inl_injective h))
  · exact absurd h (w523178 (K := K) β β' _)
  · exact absurd h.symm (w523178 (K := K) β' β _)
  · change (Sum.inr (β, true) : w529675 K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem w331885 (ω : ι → ℝ≥0) :
    (∀ α j, w767357 K dep τ ω (v929462 K dep τ α, j) = w456816 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (v929462 K dep τ) → w767357 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · rw [w068554]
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

theorem w154134 (o i : ℕ) (j : Fin n) : (w544844 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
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
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.v321964 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.v523752 13
  linarith

theorem w349137 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w893884 (hN : K.w306008) (hτ : ∀ l, τ l ≤ 1) (y : w001217 K dep) :
    ∑ j, (w959806 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) < top K τ (G.w036615.v153197 y.1)
  · simp only [w959806, if_pos hc]
    exact w716818 hN ((Nat.sub_le _ _).trans (v930255 hN hτ _))
  · simp only [w959806, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem w128626 (hN : K.w306008) (hτ : ∀ l, τ l ≤ 1) :
    ∀ x : w529675 K dep, ∑ j, (w656684 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => w893884 hN hτ y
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

theorem v582706 (hN : K.w306008) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.w311877]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem w682772 (hN : K.w306008) (hS : v088177 K dep τ) : w240415 K dep τ where
  w825512 _ := w041768 (hS.tau _)
  top_mem l := ⟨le_max_left _ _, le_max_right _ _, v930255 hN hS.tau l, fun h =>
    max_eq_left (w433826 hN (by linarith [hN.w846178.2.2.2.2.2]))⟩
  w917227 _ _ _ _ hi hi' h := w609634 (v930255 hN hS.tau) hi hi' h
  w799081 β β' i := w523178 β β' i
  w077677 x hx := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hx)
    rw [hc, w166245 (v930255 hN hS.tau)]
    exact congrArg (fun k => Sum.inl (x.1, k)) (Fin.ext (by dsimp only; omega))
  w146306 _ _ _ hi h := w149290 (v930255 hN hS.tau) hi h
  w839370 β i hi := w746967 (v930255 hN hS.tau) β i hi
  w711915 β i j hi := w494056 (v930255 hN hS.tau) β i j hi
  w005769 β j := w846700 β j
  w903596 β i := w711320 hS β i
  kind := ⟨fun
    | _, 0, _ => rfl
    | β, i + 1, hi => by
      rw [w166245 (v930255 hN hS.tau)]
      exact decide_eq_true (Nat.sub_ne_zero_of_lt hi), fun
    | (β, false) => by
      rw [w068554]
      rfl
    | (_, true) => rfl⟩
  w999859 := w290955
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
    have hW : K.w922789 ≤ K.w085161 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      refine ⟨.inr ⟨_, (Nat.sub_le _ _).trans (v930255 hN hS.tau _), fun h => ?_, rfl⟩,
        hW.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hN.w848826.le))⟩
      rw [not_not.1 (of_decide_eq_false h)]
      exact le_max_right _ _
    | .inr (_, false) => exact ⟨.inr ⟨0, Nat.zero_le _, nofun, (by simp : K.w085161 = K.w085161 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨.inl ⟨rfl, rfl⟩, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, w194011⟩ := w125234 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (w349137 _ _ (w893884 hN hS.tau)).trans (v582706 hN hY)
    · exact (w349137 _ _ (w128626 hN hS.tau)).trans (v582706 hN hI)
    · exact (w349137 _ _ (w729399 hN hS.tau ω)).trans (v582706 hN w194011)

end w240415

theorem w579321 : w125402 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact w240415.w682772 hN hS

end w439130.w906888.w682013.v992012
