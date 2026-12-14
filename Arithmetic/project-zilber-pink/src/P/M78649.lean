module
public import P.M91076
public import P.M03426
public import P.M94543

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w530933
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w883580.Cone w883580.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem w984398 {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem w135475 {u v : ℕ → ℝ≥0} (hu : Antitone u) (w573381 : Antitone v) {N : ℕ}
    (w506213 : u N = 0) (w974297 : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.w163857.w255656 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.w163857.w255656 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have w220495 : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.w163857.w255656 (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.w163857.w764793 (w573381 (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => w220495 j',
        w984398 (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', w974297]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    w984398 (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, w506213]
  simp

theorem w508548 (ha : w849085 n a) (hc : w849085 n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then w729883 p a c j j' μ else 0) =
      min (w438653 p a c k μ) (w438653 p c a k' μ) :=
  w135475 (w502081 ha μ) (w502081 hc μ) (w304327 ha μ) (w304327 hc μ) hk hk'

theorem w009981 (ha : w849085 n a) (hc : w849085 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then w729883 p a c j j' μ else 0) = min (w883580.v036057 p (a i) μ) (w883580.v036057 p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := w508548 (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [w438653]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [w890355])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem w951710 (ha : w849085 n a) (hc : w849085 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then w729883 p a c j j' μ else 0) = w883580.v036057 p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := w508548 (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((w502081 ha μ (Nat.zero_le _)).trans (w914165 (a := a) (c := c) μ).le)]
    simp [w438653]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [w890355])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem w815116 (ha : w849085 n a) (hc : w849085 n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then w729883 p a c j j' μ else 0) = w883580.v036057 p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := w508548 (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((w502081 hc μ (Nat.zero_le _)).trans (w914165 (a := a) (c := c) μ).ge)]
    simp [w438653]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [w890355])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem w200232 (γ γ' : ℝ → ℝ≥0) : 0 ≤ w025060 p γ γ' := by
  unfold w025060
  exact integral_nonneg fun μ => by positivity

theorem w274399 (γ : ℝ → ℝ≥0) : w025060 p 0 γ = 0 := by
  rw [w265864.w317289, w265864.w020824]

theorem w793485 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ v383305 p, γ μ = 0) : w883580.v036057 p γ = γ := by
  funext μ
  rw [w890355]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem w169376 {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    w727035 p (w883580.v036057 p f) := by
  refine ⟨⟨w873038 hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [w890355, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (w924496 f μ).trans (hB μ)

theorem w319608 (ha : w849085 n a) (i : ℕ) : w727035 p (w883580.v036057 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact w169376 (ha.1 i) B (hB i)

theorem w055624 (hb : w849085 n b) (he : w849085 n e) (i : ℕ) :
    w727035 p (w883580.v036057 p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact w169376 ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem w930123 (f g : ℝ → ℝ≥0) : w883580.v036057 p (f + g) = w883580.v036057 p f + w883580.v036057 p g := by
  funext μ
  simp only [Pi.add_apply, w890355]
  split_ifs <;> simp

theorem w150426 {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ v383305 p, g μ ≤ f μ) :
    w883580.v036057 p f = w883580.v036057 p g + w883580.v036057 p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, w890355]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem w236723 {δ γ γ' : ℝ → ℝ≥0} (hδ : w727035 p δ) (hγ : w727035 p γ) (hγ' : w727035 p γ') :
    w025060 p δ (γ + γ') = w025060 p δ γ + w025060 p δ γ' :=
  w298957 hγ.1 hγ'.1 hδ.1

theorem w251489 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    v376252 p n (w398937 k γ) f = ∑ i ∈ Finset.range n, if i < k then w025060 p γ (w883580.v036057 p (f i)) else 0 := by
  unfold v376252
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w398937]
  split_ifs
  · rw [w793485 hγ.2]
  · rw [show w883580.v036057 p (0 : ℝ → ℝ≥0) = 0 from w793485 fun _ _ => rfl, w274399]

theorem w739060 {δ γ γ' : ℝ → ℝ≥0} (hδ : w727035 p δ) (hγ : w727035 p γ) (hγ' : w727035 p γ') :
    w025060 p (γ + γ') δ = w025060 p γ δ + w025060 p γ' δ := by
  rw [w265864.w317289, w236723 hδ hγ hγ', w265864.w317289, w265864.w317289 δ]

theorem w716865 {x y : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) (hy : w849085 n y) (hb : w849085 n b)
    (he : w849085 n e) (hyx : ∀ i, ∀ μ ∈ v383305 p, y i μ ≤ x i μ) (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ) :
    v376252 p n x e + v376252 p n y b ≤ v376252 p n x b + v376252 p n y e := by
  unfold v376252
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have w864074 := w319608 (p := p) hy i
  have pE := w319608 (p := p) he i
  have w184345 := w055624 (p := p) hb he i
  have w043532 := w055624 (p := p) hx hy i
  have w362355 := w319608 (p := p) hx i
  have hxe : w025060 p (w883580.v036057 p (x i)) (w883580.v036057 p (e i)) =
      w025060 p (w883580.v036057 p (y i)) (w883580.v036057 p (e i)) + w025060 p (w883580.v036057 p (x i - y i)) (w883580.v036057 p (e i)) := by
    rw [w150426 (hyx i), w739060 pE w864074 w043532]
  have hxd : w025060 p (w883580.v036057 p (x i)) (w883580.v036057 p (b i - e i)) =
      w025060 p (w883580.v036057 p (y i)) (w883580.v036057 p (b i - e i)) + w025060 p (w883580.v036057 p (x i - y i)) (w883580.v036057 p (b i - e i)) := by
    rw [w150426 (hyx i), w739060 w184345 w864074 w043532]
  have hxb : w025060 p (w883580.v036057 p (x i)) (w883580.v036057 p (b i)) =
      w025060 p (w883580.v036057 p (x i)) (w883580.v036057 p (e i)) + w025060 p (w883580.v036057 p (x i)) (w883580.v036057 p (b i - e i)) := by
    rw [w150426 (w758808 i), w236723 w362355 pE w184345]
  have hyb : w025060 p (w883580.v036057 p (y i)) (w883580.v036057 p (b i)) =
      w025060 p (w883580.v036057 p (y i)) (w883580.v036057 p (e i)) + w025060 p (w883580.v036057 p (y i)) (w883580.v036057 p (b i - e i)) := by
    rw [w150426 (w758808 i), w236723 w864074 pE w184345]
  have := w200232 (p := p) (w883580.v036057 p (x i - y i)) (w883580.v036057 p (b i - e i))
  linarith

theorem w626805 (ha : w849085 n a) (hc : w849085 n c) (hb : w849085 n b) (he : w849085 n e)
    (hca : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ) (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ) :
    v376252 p n a e + v376252 p n c b =
      v376252 p n (a + c) e + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (b m - e m)) := by
  unfold v376252
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w191004 := w319608 (p := p) ha i
  have w919333 := w319608 (p := p) hc i
  have pE := w319608 (p := p) he i
  have w184345 := w055624 (p := p) hb he i
  have w159613 : w883580.v036057 p (a i ⊓ c i) = w883580.v036057 p (c i) := by
    funext μ
    simp only [w890355, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : w025060 p (w883580.v036057 p ((a + c) i)) (w883580.v036057 p (e i)) =
      w025060 p (w883580.v036057 p (a i)) (w883580.v036057 p (e i)) + w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (e i)) := by
    rw [Pi.add_apply, w930123, w739060 pE w191004 w919333]
  have hcb : w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (b i)) =
      w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (e i)) + w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (b i - e i)) := by
    rw [w150426 (w758808 i), w236723 w919333 pE w184345]
  rw [w159613, hac, hcb]
  ring

theorem w122190 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (P : Prop) [Decidable P] :
    w727035 p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact w727035.v665726 (p := p)

theorem w325214 (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    w025060 p δ (fun μ => if P then γ μ else 0) = if P then w025060 p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact w265864.w020824 δ

theorem w391935 {δ : ℝ → ℝ≥0} (hδ : w727035 p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', w727035 p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, w025060 p δ (g j j') = w025060 p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => w025060 p δ (g j j')),
    ← w265864.w065309 hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem w574608 (ha : w849085 n a) (hc : w849085 n c) (hb : w849085 n b) (he : w849085 n e)
    (w758808 : ∀ i, ∀ μ ∈ v383305 p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then w729883 p a c j j' μ else 0) = w883580.v036057 p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then w729883 p a c j j' μ else 0) = w883580.v036057 p (c i) μ)
    (w568827 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then w729883 p a c j j' μ else 0) = min (w883580.v036057 p (a i) μ) (w883580.v036057 p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (v376252 p n (w398937 (max j j') (w729883 p a c j j')) e + v376252 p n (w398937 (min j j') (w729883 p a c j j')) b) =
      v376252 p n (a + c) e + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (b m - e m)) := by
  have hγ : ∀ j j', w727035 p (w729883 p a c j j') := w405529 ha hc
  have key : ∀ j j', v376252 p n (w398937 (max j j') (w729883 p a c j j')) e +
      v376252 p n (w398937 (min j j') (w729883 p a c j j')) b =
      ∑ i ∈ Finset.range n, (w025060 p (w883580.v036057 p (e i)) (fun μ => if i < j then w729883 p a c j j' μ else 0) +
        w025060 p (w883580.v036057 p (e i)) (fun μ => if i < j' then w729883 p a c j j' μ else 0) +
        w025060 p (w883580.v036057 p (b i - e i)) (fun μ => if i < j ∧ i < j' then w729883 p a c j j' μ else 0)) := by
    intro j j'
    rw [w251489 (hγ j j'), w251489 (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w325214, w325214, w325214]
    have hB : w025060 p (w729883 p a c j j') (w883580.v036057 p (b i)) = w025060 p (w729883 p a c j j') (w883580.v036057 p (e i)) +
        w025060 p (w729883 p a c j j') (w883580.v036057 p (b i - e i)) := by
      rw [w150426 (w758808 i), w236723 (hγ j j') (w319608 he i) (w055624 hb he i)]
    rw [hB, w265864.w317289 (w883580.v036057 p (e i)), w265864.w317289 (w883580.v036057 p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold v376252
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := w319608 (p := p) he i
  have w184345 := w055624 (p := p) hb he i
  have s1 := w391935 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then w729883 p a c j j' μ else 0) (fun j j' => w122190 (hγ j j') _)
  have s2 := w391935 pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then w729883 p a c j j' μ else 0) (fun j j' => w122190 (hγ j j') _)
  have w624511 := w391935 w184345 (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then w729883 p a c j j' μ else 0) (fun j j' => w122190 (hγ j j') _)
  beta_reduce at s1 s2 w624511
  rw [s1, s2, w624511, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then w729883 p a c j j' μ else 0)) = w883580.v036057 p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then w729883 p a c j j' μ else 0)) = w883580.v036057 p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then w729883 p a c j j' μ else 0)) = w883580.v036057 p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, w930123, w739060 pE (w319608 ha i) (w319608 hc i), w265864.w317289 (w883580.v036057 p (e i)),
      w265864.w317289 (w883580.v036057 p (e i)), w265864.w317289 (w883580.v036057 p (b i - e i))]
  · funext μ
    rw [w568827 i μ]
    simp only [w890355, Pi.inf_apply]
    split_ifs <;> simp


end w883580.w530933
