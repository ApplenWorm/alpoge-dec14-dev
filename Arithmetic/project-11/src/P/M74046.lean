import P.M97351
import P.M93290

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem w098414 {l : ι} (hτ : τ l ≤ 1) : w183528 K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem w614258 (hs : w554842 K dep τ) (l : ι) :
    1 ≤ w183528 K τ l ∧ w183528 K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ w183528 K τ l ∧ w183528 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, w098414 (hs.w814941 l), ?_, ?_⟩ <;>
    simp only [w183528, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem w476290 (β : w036615 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    w473205 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [w473205, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem w917227 {β β' : w036615 dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : w473205 K dep β i = w473205 K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [w473205] using he
  · simp [w473205] at he
  · simp [w473205] at he
  · rw [w476290 β (by omega), w476290 β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem w390043 (β β' : w036615 dep) (i : ℕ) : w473205 K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [w473205]

omit [DecidableEq ι] [Fintype ι] in
theorem w726406 (x : w480783 K dep) : w473205 K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  w476290 x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem w197139 (β : w036615 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    w719274 K dep (w473205 K dep β i) = K.w070873 + i * K.w861225 := by
  cases i with
  | zero => simp [w473205, w719274]
  | succ i =>
    rw [w476290 β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem w908292 (hs : w554842 K dep τ) (β : w036615 dep) {i : ℕ}
    (hi : i ≤ w183528 K τ (G.w036615.v153197 β)) (j : Fin n) :
    w717301 K dep τ (w473205 K dep β i, j) = w646265 (G.w036615.v879376 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [w476290 β (Nat.le_of_succ_le_succ (hi.trans (w098414 (hs.w814941 _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem w851190 (hτ : ∀ l, τ l ≤ 1) (β : w036615 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), w183528 K τ (G.w036615.v153197 β) = (i : ℕ) + 1 ∧
      w766202 K dep τ (β, false) = .inl (β, i) := by
  have h := w098414 (K := K) (hτ (G.w036615.v153197 β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, w476290 β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem w144854 (β : w036615 dep) :
    w766202 K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem w368437 (hs : w554842 K dep τ) (β : w036615 dep) (j : Fin n) :
    w507064 K dep τ (w766202 K dep τ (β, false), j) =
      w646265 (G.w036615.v879376 β) (w183528 K τ (G.w036615.v153197 β)) j := by
  obtain ⟨i, hi, hf⟩ := w851190 (K := K) hs.w814941 β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem w973490 {o : ℕ} (ho : o < n) (i : ℕ) :
    (w646265 (n := n) o i : Fin n → ℝ≥0) = w152791 ⟨o, ho⟩ i := by
  funext j
  unfold w646265 w152791
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem w031312 (hs : w554842 K dep τ) (β : w036615 dep) (i : ℕ) :
    w004246 (w646265 (n := n) (G.w036615.v879376 β) (i + 1)) (w646265 (G.w036615.v879376 β) i) := by
  have ho : G.w036615.v879376 β < n := lt_of_lt_of_le β.2 (hs.w036579 (G.w036615.v153197 β)).2
  rw [w973490 ho, w973490 ho]
  exact w864363 _ i

omit [DecidableEq ι] in
theorem w779453 (hs : w554842 K dep τ) : Function.Injective (w766202 K dep τ) := by
  have hr := fun l => w098414 (K := K) (hs.w814941 l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(w917227 (hr _) (hr _) h).1]
  · exact (w390043 β β' (w183528 K τ (G.w036615.v153197 β)) h).elim
  · exact (w390043 β' β (w183528 K τ (G.w036615.v153197 β')) h.symm).elim
  · simp only [w144854, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem w361908 (ω : ι → ℝ≥0) :
    (∀ α j, w745136 K dep τ ω (w766202 K dep τ α, j) = w520435 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (w766202 K dep τ) → w745136 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem w125234 (h : K.w919035) (hs : w554842 K dep τ) :
    Fintype.card (w028244 K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (w480783 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (w536022 dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.w811410 (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (w036615 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.w345748 h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [w028244, w480783, w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (w036615 dep))]

omit [DecidableEq ι] in
theorem w525460 (h : K.w919035) (hs : w554842 K dep τ) :
    Fintype.card (w028244 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (w480783 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (w536022 dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := w125234 h hs
  have w147580 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.w118401])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans w147580, h2.trans w147580, h3.trans w147580⟩

omit [DecidableEq ι] [Fintype ι] in
theorem w006251 (h : K.w919035) (x : w028244 K dep) :
    w719274 K dep x ∈ K.level.sizes ∧ K.w544112 ≤ w719274 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.w169921
  have w513829 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.w705503.le (h.w108856 12).le
  have w300802 : K.w544112 ≤ K.w070873 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.w911584.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.w861225 :=
      mul_nonneg (Nat.cast_nonneg _) h.w026634.le
    exact w300802.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, w300802⟩
    simpa [w719274] using h.w911584.2 0 (Nat.zero_le _)
  · exact ⟨h.w911584.1, le_rfl⟩

private theorem w443935 (o i : ℕ) (j : Fin n) :
    (w646265 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold w646265
  split_ifs <;> simp

private theorem w310542 (o i : ℕ) : ∑ j : Fin n, (w646265 o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (w646265 o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => w443935 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem w407685 (h : K.w919035) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (w646265 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := w310542 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.w360916 (i := 1) (j := 13) (by norm_num)
  linarith [h.w553468, h.w429866 13]

private theorem w349137 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem w282727 (h : K.w919035) (y : w480783 K dep) :
    ∑ j, (w575901 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 y.1)
  · simpa only [w575901, hc, ↓reduceIte] using
      w407685 h (Nat.succ_le_of_lt y.2.2)
  · simp [w575901, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem w410243 (h : K.w919035) (x : w028244 K dep) :
    ∑ j, (w717301 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact w282727 h y
  · exact w407685 h (Nat.zero_le _)
  · simp [w717301]

omit [DecidableEq ι] [Fintype ι] in
private theorem w944691 (h : K.w919035) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : w536022 dep) : ∑ j, (w520435 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [w520435]
  · by_cases hc : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · simpa only [w520435, hc, ↓reduceIte] using
        w407685 h (w098414 (hτ _))
    · simp [w520435, hc]

private theorem v582706 (h : K.w919035) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.w768790]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem w409730 (h : K.w919035) (hs : w554842 K dep τ) :
    ∑ x, (w575901 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (w717301 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (w520435 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := w125234 h hs
  exact ⟨(w349137 _ _ (w282727 h)).trans (v582706 h hY),
    (w349137 _ _ (w410243 h)).trans (v582706 h hI),
    fun ω => (w349137 _ _ (w944691 h hs.w814941 ω)).trans
      (v582706 h hN)⟩

private theorem w078022 (y : ι → ℤ) (v : w028244 K dep → ℤ) (β : w036615 dep) :
    w716716 K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.w036615.v153197 β) * v (.inr (β, true)) := by
  simp [w716716, w582202]

theorem w093456 (hs : w554842 K dep τ) (z : ι → ℤ)
    (v : w028244 K dep → ℤ) :
    w521337 K dep τ z v ∘ w766202 K dep τ = G.v099498 dep z (v ∘ w766202 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : w036615 dep, w766202 K dep τ (b, false) = w766202 K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using w779453 hs h, fun h => h ▸ rfl⟩
    simp [w521337, w582202, hinj, G.v099498]
  · have w713276 : ∀ b : w036615 dep, w766202 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := w851190 (K := K) hs.w814941 b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [w521337, w582202, G.v099498, w713276]

theorem w434965 (y : ι → ℤ) (v : w028244 K dep → ℤ) (x : w480783 K dep) :
    w716716 K dep y v (.inl x) = v (.inl x) := by
  simp [w716716, w582202]

theorem w151610 (hs : w554842 K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : w028244 K dep → ℤ) :
    w078492 K dep τ u (w716716 K dep y v) ∘ w766202 K dep τ =
      G.v099498 dep (fun l => y l * u ^ w183528 K τ l) (w078492 K dep τ u v ∘ w766202 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := w851190 (K := K) hs.w814941 β
    simp only [Function.comp_apply, G.v099498, smul_eq_mul, hb, w144854, w078492, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', w473205, w434965, w078022, Nat.sub_zero]
    ring
  · simp [w078492, w716716, w582202, G.v099498]

omit [DecidableEq ι] in
theorem w842430 (hs : w554842 K dep τ) (u : ℤ) (β : w036615 dep) :
    ∃ f : (w480783 K dep → ℤ) → ℤ, ∀ v, w078492 K dep τ u v (w766202 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ w183528 K τ (G.w036615.v153197 β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := w851190 (K := K) hs.w814941 β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, w078492, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', w473205, Nat.sub_zero,
    Function.comp_apply]

end w403962.w816080
