module
public import P.M44762
public import P.M81169
public import P.M20343
public import P.M37555
public import P.M32126
public import P.M41576
public import P.M62551
public import P.M70893
public import P.M01722
public import P.M22305
public import P.M10674
public import P.M35367
public import P.M39743

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w231364
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

def w434301 (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := w883580.v036057 p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then w434301 p a m else 0

theorem w136054 {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : w727035 p (w883580.v036057 p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (v383305 p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem w093637 (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, w485894 p (f q)) :
    w485894 p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w485894.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem w805257 {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (w579418 : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = w883580.v036057 p (a i) μ := by
  have w905320 : ∀ m, low p a m i μ = if i ≤ m then w883580.v036057 p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low w434301
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [w905320]
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, w579418 n le_rfl]
    simp
  · simp only [w883580.v036057, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem w243661 {𝒦 : Set W.M.F} (h : w062227 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      w381257 (Finset.range k) u ∈ 𝒦 ∧ w530770 z (w381257 (Finset.range k) u) = ∑ m ∈ Finset.range k, w530770 z (u m)
  | 0, _ => by simp [w368836.w715694, h.zero, w530770, w225675]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := w243661 h hz k fun i hi => hu i (by omega)
    rw [w368836.w447227 h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : w630197 p}

theorem w122333 {𝒦 : Set W'.M.F} (h : w062227 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := w368836.w703333 h hy hz hx h.zero
  simp only [w903466.w360789] at e
  rw [w903466.w661912 x (y ⊞₂ z), e, w903466.w661912 y x]

theorem w716493 {𝒦 : Set W'.M.F} (h : w062227 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← w122333 h hx hy hr, w903466.w661912 x y, w122333 h hy hx hr]

theorem w821314 {𝒦 : Set W'.M.F} (h : w062227 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (w821314 h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem w092999 {𝒦 : Set W'.M.F} (h : w062227 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact w716493 h (hl y (by simp)) (hl x (by simp)) (w821314 h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem w298875 {σ : Type} {𝒦 : Set W'.M.F} (h : w062227 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : w381257 s u ∈ 𝒦 := by
  unfold w381257
  refine w821314 h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem w232322 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : w062227 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : w381257 (insert a s) u = u a ⊞₂ w381257 s u := by
  unfold w381257
  rw [w092999 h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem w213974 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : w062227 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : w381257 (s ∪ t) u = w381257 s u ⊞₂ w381257 t u := by
  induction s using Finset.induction_on with
  | empty => simp [w368836.w715694]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, w232322 h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, w232322 h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (w122333 h (hu a (by simp)) (w298875 h fun i hi => hs i (Finset.mem_union_left _ hi))
      (w298875 h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem w886462 {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : w062227 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    w381257 (s ×ˢ t) u = w381257 s fun α => w381257 t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [w368836.w715694]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have w181343 : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [w181343, w213974 h hd fun q _ => hu q, w368836.w200271 h f fun i _ => hu (f i), ih,
      w232322 h ha fun α _ => w298875 h fun β _ => hu (α, β)]
    rfl

end w883580.Cone.w231364
