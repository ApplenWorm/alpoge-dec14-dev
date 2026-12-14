module
public import P.M04298
public import P.M44331
public import P.M86220
public import P.M26364

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.w747117

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def w813137 (S : w911996 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : w131897 → ZMod (p ^ n)) : w250134 p W.M :=
  w381257 (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • w045069 S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    w628217.w220534 _ (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def w626881 (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * w868153 (U i) μ

def w098111 (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), w626881 U γ m μ


private theorem w848514 {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : w369767 (v908891 E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ v383305 p)
    (w342960 : U' ⊆ v383305 p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (w713276 : m ≠ m' ∨ w025060 p (w868153 U) (w868153 U') = 0)
    (s : OnePoint (ZMod p)) :
    w530770 (w372404 S n (w287704 U m (N'.card : ℝ≥0)⁻¹) (w352953 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
             (w372404 S n (w287704 U' m' (N'.card : ℝ≥0)⁻¹) (w352953 U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      w530770 (w045069 S n N' U m E₁ E₂) (w045069 S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with w262948
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have w053404 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have w537197 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [w262948, NNReal.coe_inv, NNReal.coe_natCast]
  have w208376 : (ε : ℝ) ≤ 3⁻¹ := by rw [w537197]; exact inv_anti₀ (by norm_num) w053404
  have w316566 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have w301124 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right w316566]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ v383305 p, w398937 j (w868153 V) i μ ≤ w398937 (j + 1) (w868153 V) i μ := by
    intro V j i μ _
    unfold w398937
    split_ifs <;> first | omega | simp
  have w418262 := w747117.w447364 hU hUI (show m + 1 ≤ n by omega)
  have w944894 := w747117.w447364 hU hUI hm.le
  have w910548 := w747117.w447364 hU' w342960 (show m' + 1 ≤ n by omega)
  have w559423 := w747117.w447364 hU' w342960 hm'.le
  rw [w877101 S (w155409 hU hUI hm) (w155409 hU' w342960 hm') (w479601 hU hUI hm w316566)
    (w479601 hU' w342960 hm' w316566) (fun i μ _ => w325717 w301124 i μ)
    (fun i μ _ => w325717 w301124 i μ) hE s]
  simp only [w045069]
  rw [w335579]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w847116 N' _ _) (by positivity))
  rw [w200430 N' _ (v376252 p n (w398937 (m + 1) (w868153 U)) (w398937 (m' + 1) (w868153 U')) +
      v376252 p n (w398937 m (w868153 U)) (w398937 m' (w868153 U')))
    (v376252 p n (w398937 (m + 1) (w868153 U)) (w398937 m' (w868153 U')) + v376252 p n (w398937 m (w868153 U)) (w398937 (m' + 1) (w868153 U')))
    (fun v _ => w877101 S w418262 w910548 w944894 w559423 (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => w299849 S w418262 w910548 w944894 w559423 (hle U m) (hle U' m') hE hvw)]
  simp only [w978819, w022187, w542367, w357135, w533796 hUI, w533796 w342960]
  rcases w713276 with w713276 | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub w316566, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [w537197] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (w025060 p (w868153 U) (w868153 U')) * hs
  · rw [hP]
    simp

private theorem w519485 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : w369767 (v908891 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : w849085 n φ) (s : OnePoint (ZMod p)) :
    w530770 (w372404 S n φ φ E₁ E₂ s) (w372404 S n (w287704 U m (N'.card : ℝ≥0)⁻¹) (w352953 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      w530770 (w628217.w220534 _ (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (w045069 S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with w262948
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have w053404 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have w537197 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [w262948, NNReal.coe_inv, NNReal.coe_natCast]
  have w208376 : (ε : ℝ) ≤ 3⁻¹ := by rw [w537197]; exact inv_anti₀ (by norm_num) w053404
  have w316566 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have w301124 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right w316566]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have w418262 := w747117.w447364 hU hUI (show m + 1 ≤ n by omega)
  have w944894 := w747117.w447364 hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ := by
    intro i μ _
    unfold w398937
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (w478053 S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', w530770 (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) =
        v376252 p n φ (w398937 (m + 1) (w868153 U)) + v376252 p n φ (w398937 m (w868153 U)) := by
    intro w _
    rw [← w714012 S hφ hE w]
    exact w877101 S hφ w418262 hφ w944894 (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    w877101 S hφ (w155409 hU hUI hm) hφ (w479601 hU hUI hm w316566) (fun _ _ _ => le_rfl)
      (fun i μ _ => w325717 w301124 i μ) hE s]
  simp only [w978819, w022187, w542367, w076295, w533796 hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub w316566, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem w107986 (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem w892419 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • w287704 (U q.2) q.1 ε) + φ =
      fun m μ => w098111 n U γ φ m μ + w626881 U γ m μ - ε * w626881 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → w626881 U γ j μ = 0 := fun h => by simp [w626881, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * w287704 (U i) m ε j μ =
      if j < m then w626881 U γ m μ else if j = m then (1 - ε) * w626881 U γ m μ else 0 := by
    intro m
    unfold w287704 w626881
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [w107986 j _ hτ, tsub_mul, one_mul]
  simp only [w098111]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem w892940 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • w352953 (U q.2) q.1 ε) + φ =
      fun m μ => w098111 n U γ φ m μ + ε * w626881 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → w626881 U γ j μ = 0 := fun h => by simp [w626881, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * w352953 (U i) m ε j μ =
      if j < m then w626881 U γ m μ else if j = m then ε * w626881 U γ m μ else 0 := by
    intro m
    unfold w352953 w626881
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [w107986 j _ hτ]
  simp only [w098111]
  ring

theorem w334891 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : w369767 (v908891 E₁ E₂))
    {U : ι → Set ℝ} (w262958 : ∀ i, MeasurableSet (U i)) (w563258 : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ v383305 p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : w849085 n φ) :
    (w813137 S n N' U γ φ E₁ E₂).w106031 ∧ (∀ s', v050344 (v908891 E₁ E₂) ((w813137 S n N' U γ φ E₁ E₂).v892529 s')) ∧
      (∀ s : OnePoint (ZMod p), (w813137 S n N' U γ φ E₁ E₂).v892529 (v343061 (K := w702044 p) p s) =
        w372404 S n (fun m μ => w098111 n U γ φ m μ + w626881 U γ m μ - (N'.card : ℝ≥0)⁻¹ * w626881 U γ m μ)
          (fun m μ => w098111 n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * w626881 U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (w702044 p))) (z : OnePoint (w702044 p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * w628217.w943908 N z (w045069 S n N' (U q.2) q.1 E₁ E₂)) +
            w628217.w943908 N z (w628217.w220534 (w143928.v254319 (w702044 p) p) (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          w628217.w943908 N z (w813137 S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with w262948
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have w053404 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have w537197 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [w262948, NNReal.coe_inv, NNReal.coe_natCast]
  have w208376 : (ε : ℝ) ≤ 3⁻¹ := by rw [w537197]; exact inv_anti₀ (by norm_num) w053404
  have w316566 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have w301124 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right w316566]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → w250134 p W.M, ξ = fun q => γ q.1 q.2 • w045069 S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : w250134 p W.M,
      c₀ = w628217.w220534 _ (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have w219096 : ∀ q, ξ q = γ q.1 q.2 • w045069 S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : w813137 S n N' U γ φ E₁ E₂ = w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have w710219 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).w106031 := fun q hq => by
    rw [w219096]
    exact (w050858 S hW (w262958 q.2) (hUI q.2) (w710219 q hq) hk hE).smul _
  have w707739 : c₀.w106031 := by
    rw [hc₀]
    exact w564828.w748948 _
  have w351976 : (w381257 (Finset.range n ×ˢ Finset.univ) ξ).w106031 := (w828786 _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ w351976.box w707739, ?_, ?_, ?_⟩
  · intro s' g hg
    have w495259 : ∀ y : W.M.F, w322504.w842033 (W.act.hom g) (W.w610832 g Unit) y = g • y := fun y => rfl
    have w459568 : w628217.hom (W.act.hom g) (W.w610832 g Unit) (w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [w151272, w054910]
      congr 1
      · refine w368836.w660159 fun q hq => ?_
        rw [w219096, w045069, w784561, w145791, w145791, ← w227901]
        have hz : (fun v => w322504.w842033 (W.act.hom g) (W.w610832 g Unit)
            (w372404 S n (w398937 (q.1 + 1) (w868153 (U q.2))) (w398937 q.1 (w868153 (U q.2))) E₁ E₂
              (Function.invFun (v343061 (K := w702044 p) p) v))) =
            fun v => w372404 S n (w398937 (q.1 + 1) (w868153 (U q.2))) (w398937 q.1 (w868153 (U q.2))) E₁ E₂
              (Function.invFun (v343061 (K := w702044 p) p) v) := by
          funext v
          rw [w495259]
          exact w587673.v050344.w424058 S (w747117.w447364 (w262958 q.2) (hUI q.2) (w710219 q hq))
            (w747117.w447364 (w262958 q.2) (hUI q.2) (w710219 q hq).le) hE _ g hg
        rw [hz]
      · refine w628217.w028829 _ _ fun t => ?_
        rw [w628217.w884748, hc₀, w628217.w714518, w495259]
        exact w587673.v050344.w424058 S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).v892529 s' =
        w322504.w842033 (W.act.hom g) (W.w610832 g Unit) ((w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).v892529 s') :=
          (w495259 _).symm
      _ = (w628217.hom (W.act.hom g) (W.w610832 g Unit) (w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).v892529 s' :=
          (w628217.w884748 _ _ _ _).symm
      _ = (w381257 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).v892529 s' := by rw [w459568]
  · intro s
    obtain ⟨ℒ, w900957, hmem⟩ := w068370 S hE s
    have w982678 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), w849085 n (w287704 (U q.2) q.1 ε) :=
      fun q hq => w155409 (w262958 q.2) (hUI q.2) (w710219 q hq)
    have w647901 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), w849085 n (w352953 (U q.2) q.1 ε) :=
      fun q hq => w479601 (w262958 q.2) (hUI q.2) (w710219 q hq) w316566
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).v892529 (v343061 (K := w702044 p) p s) =
        γ q.1 q.2 • w372404 S n (w287704 (U q.2) q.1 ε) (w352953 (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [w219096, w628217.w407761, w642012 S hW (w262958 q.2) (hUI q.2) (w710219 q hq) hk hE s]
    have w676600 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • w372404 S n (w287704 (U q.2) q.1 ε) (w352953 (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => w900957.smul _ _ (hmem _ _ (w982678 q hq) (w647901 q hq))
    have hB : (w381257 (Finset.range n ×ˢ Finset.univ) ξ).v892529 (v343061 (K := w702044 p) p s) =
        w381257 (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • w372404 S n (w287704 (U q.2) q.1 ε) (w352953 (U q.2) q.1 ε) E₁ E₂ s := by
      rw [w252297 _ ξ _ ⟨ℒ, w900957, fun q hq => (hfq q hq).symm ▸ w676600 q hq⟩ ?_]
      · exact w368836.w660159 hfq
      · intro q hq q' hq' w713276
        rw [hfq q hq, hfq q' hq', w219096, w219096, w335579, w335579]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine w848514 S hk hE (w262958 q.2) (w262958 q'.2) (hUI q.2) (hUI q'.2) (w710219 q hq) (w710219 q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (w660814 (w563258 fun h => w713276 (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.v892529 (v343061 (K := w702044 p) p s) = w372404 S n φ φ E₁ E₂ s := by
      rw [hc₀, w628217.w714518, w714012 S hφ hE s]
    have w500537 : w530770 ((w381257 (Finset.range n ×ˢ Finset.univ) ξ).v892529 (v343061 (K := w702044 p) p s))
        (c₀.v892529 (v343061 (K := w702044 p) p s)) ≤ w530770 (w381257 (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, w044525, w368836.w862793 w900957 (hmem _ _ hφ hφ) w676600,
        w044525 (w381257 (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (w391302 c₀ _ ξ)
      rw [w219096, w659468, w659468, hc₀]
      exact mul_le_mul_of_nonneg_left (w519485 S hW hk hE (w262958 q.2) (hUI q.2) (w710219 q hq) hφ s)
        (by positivity)
    rw [hsum, w628217.w649441 _ _ _ w500537, hB, hr, w110236 S hE s _ _ _ _ w982678 w647901,
      ← w532463 S (w852382 _ fun q hq => w491507 (w982678 q hq) _) hφ
        (w852382 _ fun q hq => w491507 (w647901 q hq) _) hφ hE s,
      w892419 hγ φ w316566, w892940 hγ φ]
  · intro N z
    have h1 := (w828786 _ ξ hfin N z).2
    have h2 := w628217.w661804 N z w351976 w707739
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), w628217.w943908 N z (ξ q) =
        (γ q.1 q.2 : ℝ) * w628217.w943908 N z (w045069 S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [w219096]
      exact w628217.w443476 N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end w883580.Cone
