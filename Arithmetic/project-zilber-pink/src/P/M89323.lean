module
public import P.M33943
public import P.M91076
public import P.M10878
public import P.M37865
public import P.M26377
public import P.M67300
public import P.M04298
public import P.M43210
public import P.M29024
public import P.M52070
public import P.M28180
public import P.M68071
public import P.M20557
public import P.M28837

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w871671
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : w131897 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : w131897 → ZMod (p ^ n)}


def w517651 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, w254600 p (w883580.v036057 p (w441589 N (a - c) m))

set_option maxHeartbeats 800000 in
theorem w154051 (hW : w356041) (ha : ∀ w, w849085 n (a w)) (hc : ∀ w, w849085 n (c w))
    (hac : ∀ w m, ∀ μ ∈ v383305 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (w573381 : v ∉ N) (hF : w999350 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : w131897 → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = v383305 p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, w849085 n (a' w) ∧ w849085 n (c' w)) →
      (∀ w m, ∀ μ ∈ v383305 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ v383305 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → w849085 n φ →
      (∀ m, ∀ μ ∈ v383305 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * w626881 U γ m μ = w441589 N (a' - c') m μ ∧
        w098111 n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * w626881 U γ m μ = w994188 N a' c' m μ) →
      t * v296260 p n (w994188 N a c) +
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N (a - c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) +
          N.card * t * w530770 (w851296 W (v908891 L Z')) y₀ - 3 * t * w517651 p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            w628217.v748064 (v343061 (K := w702044 p) p v) (t • w851296 W (v908891 L Z')) (w045069 S n N (U q.2) q.1 E₁ E₂) +
          w530770 (t • w851296 W (v908891 L Z')) (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          w530770 (t • w851296 W (v908891 L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with w082246
  set Λ : ℝ := (w099946 p).real Set.univ with w629838
  set G : ℝ := w517651 p n N a c with w281082
  have w809222 : (3 : ℝ) ≤ k := by rw [w082246]; exact_mod_cast hk
  have w437587 : 0 ≤ Λ := measureReal_nonneg
  have w846707 : (0 : ℝ) ≤ t := t.2
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ w262958 w563258 hUc w144738 hst w910096 w005232 hγ hφ hrel
  have hUI : ∀ i, U i ⊆ v383305 p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo w971163 hlo using w144738
  have ha' : ∀ w, w849085 n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, w849085 n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with w768611
  have he0 : 0 ≤ e := by positivity
  have w789554 : e * k = 1 := by rw [w768611]; field_simp
  have w166399 : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left w809222 he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [w768611, w082246]
  have w032940 : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← w082246, ← w768611]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub w032940]; push_cast; rw [← w082246, ← w768611]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with w359181
  set ℓ : ι → ℝ := fun i => w254600 p (w868153 (U i)) with w832117
  set w109547 : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with w446393
  have w122429 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ w109547 i ∧ w109547 i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [w446393, NNReal.coe_min]; exact min_le_left _ _⟩
  have w340323 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have w094699 : ∀ i, 0 ≤ hi i := fun i => by simp only [w359181]; nlinarith [w971163 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := w971163 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [w359181]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • w851296 W (v908891 L Z') with w099048
  have w347990 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + w109547 q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * w628217.v748064 (v343061 (K := w702044 p) p v) x (w045069 S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := w636430 S (N := N) hW (w262958 q.2) (hUI q.2) (w971163 q.2) (w094699 q.2) (hlo q.2) hm hk hE w573381 hF t hZ'
    rw [← w082246, ← w768611] at h
    have w528902 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ w528902
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : w109547 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc w109547 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (w122429 q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg w846707 (w122429 q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [w832117, w446393] at h hb ⊢
    linarith
  have w465089 := Finset.sum_le_sum w347990
  rw [Finset.sum_sub_distrib] at w465089
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set w943200 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with w128171
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with w216766
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * w109547 q.2 * ℓ q.2 with w112771
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + w109547 q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * w943200 + (1 - 3 * e) * St := by
    rw [w128171, w112771, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [w216766, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at w465089
  have w975557 : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (w122429 q.2)
  have w878965 : St ≤ t * S0 := by
    rw [w112771, w216766, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (w122429 q.2)
      have w528902 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 w528902
      linarith
  have hτ : ∀ m, w254600 p (w626881 U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (w274385 hW w262958 hUI γ m).2
  have w898539 : ∑ m ∈ Finset.range n, (m : ℝ) * w254600 p (w626881 U γ m) = w943200 := by
    rw [w128171, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w334506 : ∑ m ∈ Finset.range n, w254600 p (w626881 U γ m) = S0 := by
    rw [w216766, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have w685733 : v296260 p n (w994188 N a' c') = v296260 p n φ + w943200 + e * S0 := by
    rw [w781044 hW w262958 hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := w994188 N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, w898539, w334506]
    ring
  have hG' : w517651 p n N a' c' = (1 - 2 * e) * S0 := by
    unfold w517651
    rw [← w334506, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [w101523 hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have w469446 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N (a' - c') m)) (w883580.v036057 p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [w112771, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := w297525 hW w262958 hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t w340323
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with w310851
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have w929302 : v296260 p n (w994188 N a c) ≤ v296260 p n (w994188 N a' c') + D' := by
    have w890153 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, w310851]; ring
    unfold w883580.Cone.v296260
    rw [← w890153, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, w821773⟩ := w324403 (N := N) ha hc j
    obtain ⟨w304552, w171972, w221389⟩ := w324403 (N := N) ha' hc' j
    refine w971781 hm1 w304552 w821773 w221389 hD0 fun μ hμ => ?_
    have := w969553 (N := N) j μ fun w => w005232 w j μ hμ
    rw [← w082246] at this
    linarith [le_abs_self ((w994188 N a c j μ : ℝ) - w994188 N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, w849085 n (a₁ w)) → (∀ w, w849085 n (c₁ w)) →
      ∀ m, Measurable (w441589 N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    w659488 m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have w885433 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N (a - c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N (a' - c') m)) (w883580.v036057 p fun μ => min t μ.toNNReal) +
        D' * t := by
    have w890153 : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, w310851]; ring
    rw [← w890153, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := w922977 (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => w687995 (N := N) hW _ m hμ)
      (fun μ hμ => w687995 (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := w080115 (N := N) m μ fun w => w005232 w m μ hμ
        rw [← w082246] at this
        linarith [le_abs_self ((w441589 N (a - c) m μ : ℝ) - w441589 N (a' - c') m μ)]) t
    exact h
  have w194208 : w517651 p n N a' c' ≤ G + D' := by
    rw [w281082]
    have w890153 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, w310851]; ring
    unfold w517651
    rw [← w890153, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine w971781 (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => w687995 (N := N) hW _ m hμ)
      (fun μ hμ => w687995 (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := w080115 (N := N) m μ fun w => w005232 w m μ hμ
    rw [← w082246] at this
    linarith [neg_abs_le ((w441589 N (a - c) m μ : ℝ) - w441589 N (a' - c') m μ)]
  have w249483 := w597265 S hφ hE hF t hZ'
  have hy : w530770 x ((N.card : ℝ≥0) • y₀) = k * t * w530770 (w851296 W (v908891 L Z')) y₀ := by
    rw [w099048, w335579, NNReal.coe_natCast, ← w082246]; ring
  have w053627 : 1 ≤ k - 2 := by linarith
  have w441559 : 1 - 2 * e = e * (k - 2) := by linarith [w789554]
  have w376869 : 3 * t * w517651 p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', w441559]; field_simp
  have w157548 : 3 * t * w517651 p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * w517651 p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (w517651 p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (w517651 p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [w194208]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have w694113 : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) w053627
    linarith
  have w299918 : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ w194208
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [w310851]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) w975557
      linarith
    linarith
  have w615890 : D' = 2 * n * k * Λ * δ := by rw [w310851]; ring
  have w179759 : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left w299918 h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have w671499 : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [w615890]; ring)
  have w470157 : 0 ≤ t * e * S0 := by positivity
  have w181278 : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left w878965 he0
    linarith
  have hA1 : t * v296260 p n (w994188 N a c) ≤ t * (v296260 p n φ + w943200 + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [w929302, w685733]) w846707
  rw [← w099048] at w249483
  linarith [w465089, w249483, hy, w885433, w469446, w157548, w376869, w179759, w671499, w181278, w470157, hA1]


end w883580.w871671
