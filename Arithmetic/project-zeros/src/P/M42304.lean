module
public import P.M05742
public import P.M91437
public import P.M29024

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

def w921867 {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : w228079 r :=
  (l.map fun k => w908345 (c k) (U k)).sum

private theorem w019231 : w883580.w849085 n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem w307154 {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, w384773, w852336⟩ := ha
  obtain ⟨w367314, ⟨B, hB⟩, w948139, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (w367314 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (w384773 m μ) (w948139 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, w852336 m hm, hbz m hm, add_zero]

private theorem w231542 (f g : ℝ → ℝ≥0) : w883580.v036057 p (f + g) = w883580.v036057 p f + w883580.v036057 p g :=
  Set.indicator_add' _ _ _

private theorem w502743 {γ γ' δ : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') (hδ : w485894 p δ) :
    w025060 p (γ + γ') δ = w025060 p γ δ + w025060 p γ' δ := by
  unfold w025060
  rw [← integral_add (w883580.Cone.v817523 h hδ) (w883580.Cone.v817523 h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem w703846 {γ γ' δ : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') (hδ : w485894 p δ) :
    w025060 p δ (γ + γ') = w025060 p δ γ + w025060 p δ γ' := by
  unfold w025060
  rw [← integral_add (w883580.Cone.v817523 hδ h) (w883580.Cone.v817523 hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem w942312 {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') :
    w254600 p (γ + γ') = w254600 p γ + w254600 p γ' := by
  unfold w254600
  rw [← integral_add (w883580.Cone.w698045 h) (w883580.Cone.w698045 h')]
  congr 1

private theorem w934429 {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    w921867 (k :: l) c U = w908345 (c k) (U k) + w921867 l c U := by
  simp [w921867]

theorem w786595 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ v383305 p) : w192414 n (w908345 c U) := by
  intro i
  have hg : Measurable (w357961.w560388.w868153 U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, w357961.w560388.w868153 U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [w357961.w560388.w868153, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [w357961.w560388.w868153, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * w357961.w560388.w868153 U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * w357961.w560388.w868153 U μ ≤ c i m * w357961.w560388.w868153 U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • w357961.w560388.w868153 U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem w282112 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p) :
    w192414 n (w921867 l c U) := by
  induction l with
  | nil =>
    intro i
    have e : w921867 ([] : List ι) c U = 0 := by simp [w921867]
    rw [e]
    exact w019231
  | cons k l ih =>
    rw [w934429]
    intro i
    exact w307154 (w786595 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem w083610 : w192414 n (0 : w228079 r) := fun _ => w019231

private theorem w957670 {ι : Type} (F : w228079 r → ℝ) (h0 : F 0 = 0)
    (w081924 : ∀ b b' : w228079 r, w192414 n b → w192414 n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p) :
    F (w921867 l c U) = (l.map fun k => F (w908345 (c k) (U k))).sum := by
  induction l with
  | nil => simp [w921867, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, w228431 n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have w342960 : ∀ k' ∈ l, U k' ⊆ v383305 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [w934429, w081924 _ _ (w786595 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (w282112 l hc' hU' w342960), ih hc' hU' w342960]
    simp

private theorem w159622 {a b b' : w228079 r} (ha : w192414 n a) (hb : w192414 n b) (hb' : w192414 n b') :
    w183652 p n a (b + b') = w183652 p n a b + w183652 p n a b' := by
  unfold w183652 w883580.Cone.v376252
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, w231542]
  exact w703846 (w883580.Cone.w039053 (hb i) j).1 (w883580.Cone.w039053 (hb' i) j).1
    (w883580.Cone.w039053 (ha i) j).1

private theorem w539970 {a b b' : w228079 r} (ha : w192414 n a) (hb : w192414 n b) (hb' : w192414 n b') :
    w183652 p n (b + b') a = w183652 p n b a + w183652 p n b' a := by
  unfold w183652 w883580.Cone.v376252
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, w231542]
  exact w502743 (w883580.Cone.w039053 (hb i) j).1 (w883580.Cone.w039053 (hb' i) j).1
    (w883580.Cone.w039053 (ha i) j).1

private theorem w426397 {b b' : w228079 r} (hb : w192414 n b) (hb' : w192414 n b') :
    w790473 p n (b + b') = w790473 p n b + w790473 p n b' := by
  unfold w790473 w883580.Cone.v296260
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, w231542]
  exact w942312 (w883580.Cone.w039053 (hb i) j).1 (w883580.Cone.w039053 (hb' i) j).1

private theorem w572042 : w485894 p (w883580.v036057 p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator w883580.Cone.w196528, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem w818582 {b b' : w228079 r} (hb : w192414 n b) (hb' : w192414 n b') :
    w852782 p n (b + b') = w852782 p n b + w852782 p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p ((b + b') i j)) (w883580.v036057 p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (b i j)) (w883580.v036057 p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (b' i j)) (w883580.v036057 p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, w231542]
    exact w502743 (w883580.Cone.w039053 (hb i) j).1 (w883580.Cone.w039053 (hb' i) j).1 w572042
  simp only [w852782, key, mul_add, Finset.sum_add_distrib]

theorem w947854 (w512847 : w369767 Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p)
    (v : v617641) :
    w497057 S n (w921867 l c U) Z v = (l.map fun k => w497057 S n (w908345 (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := w802653 S (w083610 (n := n) (r := r)) 0 w512847 v
    rw [_root_.smul_zero, w903466.v720974] at h0
    have e : w921867 ([] : List ι) c U = 0 := by simp [w921867]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, w228431 n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have w342960 : ∀ k' ∈ l, U k' ⊆ v383305 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [w934429, w758648 S (w786595 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (w282112 l hc' hU' w342960) w512847 v, ih hc' hU' w342960]
    simp

theorem w917297 {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    w183652 p n (w908345 c U) (w908345 d U') = 0 := by
  unfold w183652 w883580.Cone.v376252
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → w883580.v036057 p (e • w357961.w560388.w868153 V) μ = 0 := by
    intro e V μ hV
    simp [w883580.v036057, Set.indicator_apply, w357961.w560388.w868153, hV]
  unfold w025060
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w908345, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem w953755 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p)
    {a : w228079 r} (ha : w192414 n a) :
    w183652 p n a (w921867 l c U) = (l.map fun k => w183652 p n a (w908345 (c k) (U k))).sum := by
  exact w957670 (fun b => w183652 p n a b)
    (by simp [w183652, w883580.Cone.v376252, w025060, w883580.v036057])
    (fun b b' hb hb' => w159622 ha hb hb') l hc hU hUI

theorem w481181 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p)
    {a : w228079 r} (ha : w192414 n a) :
    w183652 p n (w921867 l c U) a = (l.map fun k => w183652 p n (w908345 (c k) (U k)) a).sum := by
  exact w957670 (fun b => w183652 p n b a)
    (by simp [w183652, w883580.Cone.v376252, w025060, w883580.v036057])
    (fun b b' hb hb' => w539970 ha hb hb') l hc hU hUI

theorem w775706 {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    w921867 l c U ∘ Fin.rev = w921867 l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [w921867]
  | cons k l ih =>
    rw [w934429, w934429, ← ih]
    rfl

theorem w758778 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p) :
    w790473 p n (w921867 l c U) = (l.map fun k => w790473 p n (w908345 (c k) (U k))).sum := by
  exact w957670 (fun b => w790473 p n b) (by simp [w790473, w883580.Cone.v296260, w254600, w883580.v036057])
    (fun b b' hb hb' => w426397 hb hb') l hc hU hUI

theorem w481177 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, w228431 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p) :
    w852782 p n (w921867 l c U) = (l.map fun k => w852782 p n (w908345 (c k) (U k))).sum := by
  exact w957670 (fun b => w852782 p n b) (by simp [w852782, w025060, w883580.v036057])
    (fun b b' hb hb' => w818582 hb hb') l hc hU hUI

theorem w660950 {a : w228079 r} (ha : w948984 p a) {μ : ℝ} (hμ : μ ∈ v383305 p) (U : Set ℝ) :
    w948984 p (w908345 (w112503 a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * w357961.w560388.w868153 U ν ≤ a i.castSucc j μ / μ.toNNReal * w357961.w560388.w868153 U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * w357961.w560388.w868153 U ν ≤ a i.succ j μ / μ.toNNReal * w357961.w560388.w868153 U ν
    gcongr

theorem w152075 {a : w228079 r} (ha : w518834 p a) {μ : ℝ} (hμ : μ ∈ v383305 p) (U : Set ℝ) :
    w518834 p (w908345 (w112503 a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * w357961.w560388.w868153 U ν ≤ a i.castSucc j μ / μ.toNNReal * w357961.w560388.w868153 U ν
  gcongr

theorem w634341 {a : w228079 r} {μ : ℝ} (hμ : μ ∈ v383305 p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    w118923 p (w868153 U) (w908345 (w112503 a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * w357961.w560388.w868153 U ν ≤
    a i.succ j μ / μ.toNNReal * w357961.w560388.w868153 U ν + w357961.w560388.w868153 U ν
  calc a i.castSucc j μ / μ.toNNReal * w357961.w560388.w868153 U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * w357961.w560388.w868153 U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end w920300.w047857.w925054
