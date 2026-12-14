module
public import P.M10878
public import P.M26364
public import P.M61024
public import P.M11992
public import P.M73323
public import P.M44331
public import P.M90746
public import P.M36513
public import P.M33943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem w707365 (f g : ℕ → ℝ → ℝ≥0) : v376252 p n f g = v376252 p n g f := by
  unfold v376252
  exact Finset.sum_congr rfl fun i _ => w885806.w714753 _ _

private theorem w573592 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : w849085 n δ) (hf : ∀ q ∈ t, w849085 n (f q)) (hg : w849085 n g)
    (hF : ∀ i, w883580.v036057 p (F i) = ∑ q ∈ t, w q • w883580.v036057 p (f q i) + w883580.v036057 p (g i)) :
    v376252 p n δ F = ∑ q ∈ t, (w q : ℝ) * v376252 p n δ (f q) + v376252 p n δ g := by
  have hi : ∀ i, w025060 p (w883580.v036057 p (δ i)) (w883580.v036057 p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * w025060 p (w883580.v036057 p (δ i)) (w883580.v036057 p (f q i)) +
        w025060 p (w883580.v036057 p (δ i)) (w883580.v036057 p (g i)) := by
    intro i
    rw [hF i, w298957 (w885806.w093637 t _ fun q hq => (w552995.w945975 (hf q hq) i).smul (w q))
      (w552995.w945975 hg i) (w552995.w945975 hδ i),
      w885806.w850928 t w _ (fun q hq => w552995.w945975 (hf q hq) i)
        (w552995.w945975 hδ i)]
  unfold v376252
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem w426739 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : w885806.w875249 N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : w849085 n φ) (hA : w849085 n (w418272 N a c)) (hC : w849085 n (w994188 N a c)) :
    v376252 p n (w418272 N a c) φ + v376252 p n (w994188 N a c) φ = ∑ w ∈ N, (v376252 p n (a w) φ + v376252 p n (c w) φ) := by
  have hi : ∀ i, w025060 p (w883580.v036057 p (φ i)) (w883580.v036057 p (w418272 N a c i)) +
      w025060 p (w883580.v036057 p (φ i)) (w883580.v036057 p (w994188 N a c i)) =
        ∑ w ∈ N, (w025060 p (w883580.v036057 p (φ i)) (w883580.v036057 p (a w i)) + w025060 p (w883580.v036057 p (φ i)) (w883580.v036057 p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (w883580.v036057 p (a w i) + w883580.v036057 p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (w883580.v036057 p (a w i) + w883580.v036057 p (c w i)) := by simp
    rw [← w298957 (w552995.w945975 hA i) (w552995.w945975 hC i) (w552995.w945975 hφ i),
      w885806.w243409 H i, e1,
      w885806.w850928 N _ _ (fun w _ => (w552995.w945975 (H.ha w) i).add
        (w552995.w945975 (H.hc w) i)) (w552995.w945975 hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, w298957 (w552995.w945975 (H.ha w) i) (w552995.w945975 (H.hc w) i)
      (w552995.w945975 hφ i)]
  have rhs : ∑ w ∈ N, (v376252 p n (a w) φ + v376252 p n (c w) φ) = ∑ w ∈ N, (v376252 p n φ (a w) + v376252 p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [w707365 (a w), w707365 (c w)]
  rw [rhs, w707365 (w418272 N a c), w707365 (w994188 N a c)]
  unfold v376252
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem w036407 (hW : w356041) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v))
    (hc : ∀ v, w849085 n (c v)) (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {U : ι → Set ℝ} (w262958 : ∀ i, MeasurableSet (U i))
    (w563258 : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = v383305 p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep (v908891 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ w849085 n φ ∧
      (∀ m, ∀ μ ∈ v383305 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * w626881 U γ m μ = w441589 N (a - c) m μ ∧
        w098111 n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * w626881 U γ m μ = w994188 N a c m μ) ∧
      (w813137 S n N U γ φ E₁ E₂ ⊞₂ w784561 N y).w106031 ∧
      (∀ s : OnePoint (ZMod p), (w813137 S n N U γ φ E₁ E₂ ⊞₂ w784561 N y).v892529 (v343061 (K := w702044 p) p s) =
        w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s) ∧
      ∀ s : OnePoint (ZMod p), w225675 (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v)) (w045069 S n N (U q.2) q.1 E₁ E₂)) +
          w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v)) (w628217.w220534 (w143928.v254319 (w702044 p) p) (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v)) (w784561 N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v w573381 m i μ hμ
    simp only [w573381, ↓reduceDIte]
    exact Classical.choose_spec (hconst v w573381 m i) μ hμ
  have H : w885806.w875249 N n a c U ω := ⟨hW, ha, hc, hac, hk, w563258, hUc, hω⟩
  set γ := w885806.w422785 N n ω with w228540
  set φ := w885806.w705425 N n a c U γ with w121837
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [w228540, w885806.w422785, not_lt.2 hm]
  have hφ : w849085 n φ := w885806.w735467 H w262958
  have hUI : ∀ i, U i ⊆ v383305 p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, w027000, -⟩ := w334891 S hW hk hE w262958 w563258 hUI γ hγ hφ
  have hA := w897255 (N := N) hW ha hc hac
  have hC := w156049 (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ v383305 p, w994188 N a c i μ ≤ w418272 N a c i μ := fun i μ hμ =>
    (w649752 (N := N) hW ha hc hac i μ hμ).1
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have w053404 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have w301124 : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right w316566, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) w053404
    linarith
  have w710219 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ v383305 p → w626881 U γ m μ = 0 := by
    intro m μ hμ
    unfold w626881
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (w747117.w533796 (hUI i)) μ
    rw [← h]
    simp [w883580.v036057, hμ]
  have w213379 : ∀ j μ, μ ∉ v383305 p → φ j μ = 0 := by
    intro j μ hμ
    simp [w121837, w885806.w705425, w994188, w883580.v036057, hμ]
  have w794002 : (fun m μ => w098111 n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * w626881 U γ m μ) = w994188 N a c := by
    funext m μ
    by_cases hμ : μ ∈ v383305 p
    · exact w885806.w356557 H hμ m
    · simp [w098111, hoff _ _ hμ, w213379 _ _ hμ, w994188, w883580.v036057, hμ]
  have w459112 : (fun m μ => w098111 n U γ φ m μ + w626881 U γ m μ - (N.card : ℝ≥0)⁻¹ * w626881 U γ m μ) =
      w418272 N a c := by
    funext m μ
    by_cases hμ : μ ∈ v383305 p
    · have hle : (N.card : ℝ≥0)⁻¹ * w626881 U γ m μ ≤ w098111 n U γ φ m μ + w626881 U γ m μ :=
        (mul_le_of_le_one_left (by positivity) w316566).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (w885806.w585636 H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (w885806.w356557 H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, w885806.w474295 N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [w885806.w441818 H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, w885806.w121574 H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [w098111, hoff _ _ hμ, w213379 _ _ hμ, w418272, w883580.v036057, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (w813137 S n N U γ φ E₁ E₂).v892529 (v343061 (K := w702044 p) p s) =
      w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s := by
    intro s
    rw [w027000 s, w459112, w794002]
  have w043907 : ∀ s, v050344 Z (v812354 p N y s) := fun s => by
    refine w265864.w448632 (fun v w573381 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    simpa only [w714229.w737623] using hy w hw
  have w178158 : ∀ {b e : ℕ → ℝ → ℝ≥0}, w849085 n b → w849085 n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      v050344 Z x → w530770 (w372404 S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    w145035 w512847 (w885806.w261329 S hb he hE t) (w587673.v050344.w424058 S hb he hE t) hx
  have w500537 : ∀ s : OnePoint (ZMod p), w530770 ((w813137 S n N U γ φ E₁ E₂).v892529 (v343061 (K := w702044 p) p s))
      ((w784561 N y).v892529 (v343061 (K := w702044 p) p s)) ≤ w530770 (w813137 S n N U γ φ E₁ E₂) (w784561 N y) := by
    intro s
    rw [hT s, w336367, w178158 hA hC s _ (w043907 s), w044525]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ w530770 (γ q.1 q.2 • w045069 S n N (U q.2) q.1 E₁ E₂) (w784561 N y) := by
      intro q hq
      rw [w044525, w659468, w045069, w659468]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (w847116 N y _)
      refine (Finset.sum_eq_zero fun v w573381 => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [w044525]
      exact w178158 (w747117.w447364 (w262958 q.2) (hUI q.2) (w710219 q hq))
        (w747117.w447364 (w262958 q.2) (hUI q.2) (w710219 q hq).le) w _ (hy v w573381)
    have hcc : 0 ≤ w530770 (w784561 N y) (w628217.w220534 (w143928.v254319 (w702044 p) p) (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [w044525]
      refine le_trans (le_of_eq ?_) (w618355 N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [w044525]
      exact w178158 hφ hφ _ _ (hy w hw)
    have w046396 := w885806.w391302 (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • w045069 S n N (U q.2) q.1 E₁ E₂) (w784561 N y)
    unfold w813137
    refine le_trans (add_nonneg ?_ hcc) (w828581 _ _ _)
    rw [w044525]
    exact (Finset.sum_nonneg hpc).trans w046396
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨w885806.w585636 H m hμ, w885806.w356557 H hμ m⟩,
    hsfin.box (w739140 N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [w628217.w649441 _ _ _ (w500537 s), hT s, w336367]
  have hn : w225675 (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s ⊞₂ v812354 p N y s) ^ 2 =
      w225675 (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s) ^ 2 + w225675 (v812354 p N y s) ^ 2 :=
    w885806.w421787 w512847 (w885806.w261329 S hA hC hE s)
      (w587673.v050344.w424058 S hA hC hE s) (w043907 s)
  have w414016 : w225675 (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s) ^ 2 =
      v376252 p n (w418272 N a c) (w418272 N a c) + v376252 p n (w994188 N a c) (w994188 N a c) := by
    rw [← w206583]
    exact w877101 S hA hA hC hC hCA hCA hE s
  have w982678 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), w849085 n (w287704 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => w747117.w155409 (w262958 q.2) (hUI q.2) (w710219 q hq)
  have w647901 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), w849085 n (w352953 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => w747117.w479601 (w262958 q.2) (hUI q.2) (w710219 q hq) w316566
  have w347990 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (v376252 p n (w418272 N a c) (w287704 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        v376252 p n (w994188 N a c) (w352953 (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v)) (w045069 S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← w877101 S hA (w982678 q hq) hC (w647901 q hq) hCA (fun i μ _ => w747117.w325717 w301124 i μ) hE s]
    refine w329944 S hW (w262958 q.2) (hUI q.2) (w710219 q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v w573381 μ hμ => hω v w573381 q.1 q.2 μ hμ) ?_ w512847 hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (w885806.w771551 hW (hUI q.2 hμ))
    rw [w885806.w474399 N hω q.1 q.2 hμ0 hμ]
    have hg : w885806.w306017 N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [w228540, w885806.w422785, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum w347990
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have w058356 : ∑ w ∈ N, (v376252 p n (a w) φ + v376252 p n (c w) φ) ≤ w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v))
      (w628217.w220534 (w143928.v254319 (w702044 p) p) (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [w628217.w915378, Finset.sum_map]
    simp only [w714229.w737623]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [w044525, ← w714012 S hφ hE w]
    refine le_trans (le_of_eq ?_) (w828581 _ _ _)
    rw [w044525 (w372404 S n φ φ E₁ E₂ w), w877101 S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, w178158 hφ hφ w _ (hy w hw), add_zero]
  have w215061 : w225675 (v812354 p N y s) ^ 2 ≤ w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v)) (w784561 N y) := by
    have h1 : w225675 (w784561 N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, w530770 (y w) (w372404 S n (a v) (c v) E₁ E₂ v) ≤
        w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => y (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
          w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
            (Function.invFun (v343061 (K := w702044 p) p) v)) (w784561 N y) :=
      w502333 N y fun w => w372404 S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, w530770 (y w) (w372404 S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [w044525]
        exact w178158 (ha v) (hc v) v _ (hy w hw)
    have w833458 : (fun v => y (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
          w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
            (Function.invFun (v343061 (K := w702044 p) p) v)) = (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v)) (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂
          (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂ y (Function.invFun (v343061 (K := w702044 p) p) v)) := funext fun v => w661912 _ _
    have w254702 : w225675 (v812354 p N y s) = w225675 (w784561 N y) := by rw [← w336367 N y s, w628217.w528274]
    rw [w833458, h0, add_zero, ← w254702] at h1
    exact h1
  have w901416 := w573592 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => w287704 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA w982678 hφ (fun i => w885806.w052723 H i)
  have w475855 := w573592 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => w352953 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC w647901 hφ (fun i => w885806.w258132 H i)
  beta_reduce at w901416 w475855
  have w390224 := w426739 H hφ hA hC
  rw [hn, w414016]
  linarith

end w883580.Cone
