import P.M08194

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open scoped NNReal

namespace w970615

variable {T : w439130.w673368} {s : w816080} {m : ℕ}

theorem w813685 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem w162761 (β β' : G.w036615 T.dep) : (Pi.single β (1 : ℝ≥0) : G.w036615 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | w713276
  · simp
  · simp [w713276]

theorem w503276 (h : T.v855993) (l : T.ι) : ∃ β : G.w036615 T.dep, G.w036615.v153197 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem w539704 (h : T.v855993) : Fintype.card (G.w036615 T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.w036615 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.w036615 T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem w280887 (h : T.v855993) (U : Finset T.ι) : G.o097893 T.dep U ≤ T.k ^ 2 := by
  unfold G.o097893
  exact (Finset.card_le_univ _).trans (w539704 h)

theorem v207317 (h : v724991 T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem w778384 (h : v724991 T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := v207317 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem w562402 (h : v724991 T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := v207317 h
  have h3 := w778384 h
  have hA := h.A
  have w671926 := s.w722946
  rw [abs_le]; constructor <;> linarith

theorem w567562 (h : v724991 T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := v207317 h
  have h3 := w778384 h
  have hA := h.A
  have w671926 := s.w722946
  have w127254 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.w161285.le
  have hN := h.N
  have w927398 : 0 < s.ε * s.N := mul_pos s.ε_pos s.w161285
  rw [abs_le]; constructor <;> linarith

theorem w570560 (h : v724991 T s m) {γ : ℝ} (w528902 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := v207317 h
  have h3 := w778384 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right w528902 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg w528902 s.w161285.le
  rw [abs_le]; constructor <;> linarith

theorem w064340 (h : v724991 T s m) (U : Finset T.ι) {θ : ℝ} (w965683 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.o097893 T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := v207317 h
  have h3 := w778384 h
  have hnb : (G.o097893 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.o097893 T.dep U ≤ m ^ 2 := (w280887 h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have w671926 := s.w722946
  have w789831 : (G.o097893 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA w671926.le (sq_nonneg _)
  have w570746 : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have w207769 : 0 ≤ (G.o097893 T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) w671926.le
  have w467238 : θ * s.N ≤ θ := mul_le_of_le_one_right w965683 h.N
  have w405681 : 0 ≤ θ * s.N := mul_nonneg w965683 s.w161285.le
  rw [abs_le]; constructor <;> linarith

theorem w586899 (h : v724991 T s m) (β : G.w036615 T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    w588642.v364617 T m (G.w816080.w907786 (V := w300491 T) T.dep β α) ∧ w588642.v414455 T (G.w816080.w907786 (V := w300491 T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold w588642.v364617
  refine ⟨fun β' => ⟨w162761 β β', w162761 β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.w036615 T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact w813685

theorem w669934 (h : v724991 T s m) (β : G.w036615 T.dep) :
    w588642.v364617 T m (⟨0, 0, Pi.single β 1, 0⟩ : w588642 T) ∧ w588642.v414455 T (⟨0, 0, Pi.single β 1, 0⟩ : w588642 T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold w588642.v364617
  refine ⟨fun β' => ⟨zero_le_one, w162761 β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.w036615 T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact w813685
  · have := w778384 h
    have := v207317 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem w051934 (h : v724991 T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (w399353 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    w588642.v364617 T m (G.w816080.v036057 (V := w300491 T) T.dep s ω γ) ∧ w588642.v414455 T (G.w816080.v036057 (V := w300491 T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold w588642.v364617
  obtain ⟨l, hl⟩ := w399353
  obtain ⟨β, hβ⟩ := w503276 h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.w036615.v153197 β)
  rw [hβ]
  exact hl

theorem w011585 (h : v724991 T s m) {y : w300491 T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (w965683 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    w588642.v364617 T m (G.w816080.w305471 (V := w300491 T) T.dep s y U θ) := by
  unfold w588642.v364617
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := w503276 h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, w064340 h U w965683 (hθ.trans hk), hy⟩
  · show (if G.w036615.v153197 β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.w036615.v153197 β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact w813685

theorem w994405 (h : v724991 T s m) :
    (G.w816080.M (V := w300491 T) T.dep s).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v414455 T a) := by
  have w265939 : ∀ β, (G.w816080.w142726 (V := w300491 T) T.dep s β).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v414455 T a) :=
    fun β => ⟨w586899 h β (w562402 h), w669934 h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := w503276 h.wf l
  have w713276 : (Finset.univ : Finset (G.w036615 T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.w816080.M
  split
  · rename_i he
    exact absurd he w713276
  · exact (w689164.w681540 ..).2 ⟨w265939 _, List.forall_mem_map.2 fun β _ => w265939 β⟩

theorem w467936 (h : v724991 T s m) :
    (G.w816080.v129527 (V := w300491 T) T.dep s).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v414455 T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨w994405 h, (w689164.w103885 ..).2 ⟨w051934 h (fun _ => le_rfl) ⟨l, w813685⟩
    (w570560 h zero_le_one (v207317 h)), List.forall_mem_map.2 fun β _ => w586899 h β (w567562 h)⟩⟩

end w970615

open w970615

theorem w637066 : w557635 := fun _ _ _ h => ⟨w994405 h, w467936 h⟩

theorem w038118 : w208370 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : w588642 T, w588642.v364617 T m a ∧ w588642.v414455 T a → w588642.v364617 T m a ∧ w588642.v561655 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine w689164.v783589.v011456 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have w534591 : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨w689164.v783589.mono hfix (w994405 h), ⟨w011585 h w534591.1.1 w534591.1.2.1 w534591.1.2.2 (fun _ => w534591.2), rfl⟩⟩,
      w689164.v783589.mono hfix (w467936 h)⟩
  | c ω γ =>
    have w534591 : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨w689164.v783589.mono hfix (w994405 h), hfix _ (w051934 h w534591.1 w534591.2.1
      (w570560 h w534591.2.2.1 (w534591.2.2.2.trans hk)))⟩, w689164.v783589.mono hfix (w467936 h)⟩

theorem w013403 : w636202 := by
  intro T s m h z U θ w112801
  have w501082 : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := w112801
  have hfix : ∀ a : w588642 T, w588642.v364617 T m a ∧ w588642.v414455 T a → w588642.v364617 T m a ∧ w588642.v561655 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨w689164.v783589.mono hfix (w994405 h),
    ⟨w011585 h w501082.1 w501082.2.1 w501082.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, w689164.v783589.mono hfix (w467936 h)⟩

end w439130.E.w541061
