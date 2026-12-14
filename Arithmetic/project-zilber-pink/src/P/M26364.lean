module
public import P.M04298
public import P.M81169
public import P.M90102
public import P.M94543

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w747117
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w986958 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (w868153 U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem w159508 {U : Set ℝ} (hUI : U ⊆ v383305 p) (μ : ℝ) : w868153 U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [w868153, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [w868153, hμ]

omit [Fact p.Prime] in
theorem w533796 {U : Set ℝ} (hUI : U ⊆ v383305 p) : w883580.v036057 p (w868153 U) = w868153 U := by
  funext μ
  by_cases h : μ ∈ v383305 p
  · simp [w883580.v036057, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [w883580.v036057, h, w868153, hμ]

theorem w534194 {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem w797619 : w849085 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem w491507 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem w390647 {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) : w849085 n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem w852382 {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, w849085 n (a i)) :
    w849085 n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (w797619 (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact w390647 (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem w447364 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {j : ℕ} (hj : j ≤ n) :
    w849085 n (w398937 j (w868153 U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w398937
    split_ifs
    · exact w986958 hU
    · exact measurable_const
  · unfold w398937
    split_ifs
    · exact w159508 hUI μ
    · simp
  · unfold w398937
    split_ifs <;> first | omega | simp
  · unfold w398937
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem w155409 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : w849085 n (w287704 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w287704
    split_ifs
    · exact w986958 hU
    · exact (w986958 hU).const_smul _
    · exact measurable_const
  · unfold w287704
    split_ifs
    · exact w159508 hUI μ
    · exact (w534194 tsub_le_self _ μ).trans (w159508 hUI μ)
    · simp
  · unfold w287704
    split_ifs <;> first | omega | exact le_rfl | exact w534194 tsub_le_self _ μ | simp
  · unfold w287704
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem w479601 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : w849085 n (w352953 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w352953
    split_ifs
    · exact w986958 hU
    · exact (w986958 hU).const_smul _
    · exact measurable_const
  · unfold w352953
    split_ifs
    · exact w159508 hUI μ
    · exact (w534194 hε _ μ).trans (w159508 hUI μ)
    · simp
  · unfold w352953
    split_ifs <;> first | omega | exact le_rfl | exact w534194 hε _ μ | simp
  · unfold w352953
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem w325717 {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    w352953 U m ε i μ ≤ w287704 U m ε i μ := by
  unfold w352953 w287704
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem w298875 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X} (h : w062227 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : w381257 s u ∈ 𝒦 := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w391302 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, w530770 z (u i) ≤ w530770 z (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (l.map fun i => w530770 z (u i)).sum ≤ w530770 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [w828581 z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem w068370 (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, w849085 n a → w849085 n c → w372404 S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, w900957, hG, -⟩ := w265864.w126647 S (w418397 (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, w849085 n a → ∀ m, w727035 p (w883580.v036057 p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [w883580.v036057, h]
    · simp [w883580.v036057, hμ]
  refine ⟨ℒ, w900957, fun a c ha hc => ?_⟩
  simp only [w372404, w501155]
  exact w900957.box _ (w298875 w900957 _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (w298875 w900957 _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem w487934 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : w372404 S n (t • a) (t • c) E₁ E₂ s = t • w372404 S n a c E₁ E₂ s := by
  have hl := (w418397 (p := p) hE s).1
  simp only [w372404, w501155]
  rw [w524991 S ha t hl.v206528, w524991 S hc t hl.snd, w658576]

theorem w115828 (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) : w372404 S n 0 0 E₁ E₂ s = 0 := by
  have hl := (w418397 (p := p) hE s).1
  simp only [w372404, w501155]
  rw [w549911 S hl.v206528, w549911 S hl.snd, w360789]

theorem w110236 {κ : Type} (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, w849085 n (a i)) (hc : ∀ i ∈ t, w849085 n (c i)) :
    w381257 t (fun i => w i • w372404 S n (a i) (c i) E₁ E₂ s) =
      w372404 S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, w900957, hmem⟩ := w068370 S hE s
  induction t using Finset.induction_on with
  | empty => simp [w115828 S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, w849085 n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, w849085 n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [w703576.w517465.v354434 ⟨ℒ, w900957, fun j hj => w900957.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      w532463 S (w491507 hai _) (w852382 t fun j hj => w491507 (ha' j hj) _)
        (w491507 hci _) (w852382 t fun j hj => w491507 (hc' j hj) _) hE s,
      w487934 S hai hci hE]

theorem w151272 {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M M' : w322504.{0} K}
    (φ : M.tov747052.Hom M'.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) (ξ η : w628217 Λ M) :
    w628217.hom φ hφ (ξ ⊞₂ η) = w628217.hom φ hφ ξ ⊞₂ w628217.hom φ hφ η :=
  w560912.w464533 _ _ _ (w775528.w646605 φ hφ) ξ η

theorem w145791 {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M M' : w322504.{0} K}
    (φ : M.tov747052.Hom M'.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) (t : ℝ≥0)
    (ξ : w628217 Λ M) : w628217.hom φ hφ (t • ξ) = t • w628217.hom φ hφ ξ :=
  w560912.w903514 _ _ _ t ξ

theorem w054910 {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M M' : w322504.{0} K}
    (φ : M.tov747052.Hom M'.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) {σ : Type}
    (s : Finset σ) (u : σ → w628217 Λ M) : w628217.hom φ hφ (w381257 s u) = w381257 s fun i => w628217.hom φ hφ (u i) := by
  unfold w381257
  have key : ∀ l : List σ,
      w628217.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => w628217.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact w560912.w200962 _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [w151272, ih]
  exact key _

omit [Fact p.Prime] in
theorem w221163 (c : ℝ≥0) (g : ℝ → ℝ≥0) : w883580.v036057 p (c • g) = c • w883580.v036057 p g := by
  funext μ
  by_cases h : μ ∈ v383305 p <;> simp [w883580.v036057, h]

theorem w423692 (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : w025060 p (c • g) (d • g') = c * d * w025060 p g g' := by
  simp only [w025060, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem w357135 (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    v376252 p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * w025060 p (w883580.v036057 p g) (w883580.v036057 p g') := by
  simp only [v376252, w221163, w423692, Finset.sum_mul]

theorem w076295 (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    v376252 p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * w025060 p (w883580.v036057 p (a k)) (w883580.v036057 p g) := by
  simp only [v376252, w221163]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := w423692 (p := p) 1 (β k) (w883580.v036057 p (a k)) (w883580.v036057 p g)
  simpa using h

theorem w660814 {U U' : Set ℝ} (h : Disjoint U U') : w025060 p (w868153 U) (w868153 U') = 0 := by
  have h0 : ∀ μ, (w868153 U μ : ℝ) * w868153 U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [w868153, hμ']
    · simp [w868153, hμ]
  simp [w025060, h0]

omit [Fact p.Prime] in
theorem w542367 (j : ℕ) (g : ℝ → ℝ≥0) :
    w398937 j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold w398937
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem w978819 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    w287704 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • w868153 U := by
  funext k
  unfold w287704
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem w022187 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    w352953 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • w868153 U := by
  funext k
  unfold w352953
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem w200430 {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v w573381
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, w573381⟩
    rw [← Finset.add_sum_erase t _ w573381, hA v w573381,
      Finset.sum_congr rfl fun w hw => hB v w573381 w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem w573381, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end w883580.w747117
