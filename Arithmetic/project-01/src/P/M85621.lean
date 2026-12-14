module
public import P.M52403
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

namespace w673661

variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g)

theorem w374782 (hL : 𝓗.v602443) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.v606273 x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (w573381 : w303889.v864413 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.v137121 x a v e e' =
      ∑ i, ∑ j, 𝓗.v412643 x E₀ e i * 𝓗.v412643 x E₀ e' j * 𝓗.v137121 x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v w573381 a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v w573381 a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.v137121 x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.v137121 x a v e e') := by ring
    _ = ∑ i, 𝓗.v412643 x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.v137121 x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.v412643 x E₀ e i * 𝓗.v412643 x E₀ e' j * 𝓗.v137121 x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem w449866 {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.v137121 x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.v137121 x a (v t) e e' := by
  simp only [w303889.v137121, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem w645529 {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (w573381 : ∀ t, w303889.v864413 𝒞 x (v t)) :
    w303889.v864413 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, w573381 t G hG, mul_zero]

theorem w230112 {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.w016201 1 s
  have w417284 : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.v904578 h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.v707039 (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.v073861 h3
  have w963490 : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.v904578 w963490 h4
  have w404545 : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have w095809 : k * t ≤ G^[5] s := hg.v904578 w963490 w404545
  have w911673 : k * t * s ≤ G^[6] s := hg.v904578 w095809 (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.v707039 w417284 h1
  have w458281 : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.v707039 (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.v707039 w458281 w911673) (by norm_num)

end w673661

open w673661 in
public theorem w792108 : w673661 := by
  intro G G' hG w674590 w618489 s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL w926297 w573381 A hrank
  obtain ⟨-, hL2, w643367, w229907⟩ := hL L' x w926297.isOpen
  have w341762 : aeval x (𝓗.D E₀) ≠ 0 := w926297.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [w926297.base, w926297.one, map_one]
  set H := 𝓗.v412643 x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.v137121 x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have w631487 (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.v137121 x a₀ (v t) e e' := by
    have h2 := w374782 𝓗 hL w926297.isOpen (w573381 t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 w341762), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have w750152 : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 w341762
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => w631487 e q.1 q.2
  have w740747 : w954254 (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have w105152 : k ≤ g := by
    obtain ⟨row, w908846⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have w557112 : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := w908846
    rw [hfac] at w557112
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 w557112))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (w229907 (v t) (w573381 t).1 a₀ (E₀ i) (E₀ j)).1]
  have w946260 {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : w303889.v864413 𝒞 x v')
      (h0 : ∀ i j, 𝓗.v137121 x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.v137121 x a₀ v' e e' = 0 := by
    have h2 := w374782 𝓗 hL w926297.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 w341762)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := w645529 c fun t => (w573381 t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (w573381 _).2.1]
    have h0 (i j : Fin g) : 𝓗.v137121 x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [w449866]
      calc ∑ t, c t * 𝓗.v137121 x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.v137121 x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have w264725 := w926297.injective _ htan ha₀ (w946260 htan h0) (T t₀)
    simpa [Finset.sum_apply, (w573381 _).2.2] using w264725
  have w477261 : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [w303889.v412643, w341762]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have w980622 : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.w849280
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have w099518 : k ≤ s := w105152.trans hgs
  have w925897 : card τ ≤ s * s := w980622.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have w348618 : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) w105152
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, w967563⟩ := w618489 s g k 𝓗.E τ L' H B col _ (by omega) hsym hind w477261 w740747
    (w926297.positive _ w348618)
  rw [heq] at w967563
  have w117693 := w926297.w686491
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have w552452 := w674590 (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => w643367 a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.v137121 x a (v t) e e'
      rw [w631487, (w229907 (v t) (w573381 t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := w230112 hG w099518 w925897
  have w050874 : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at w050874
  have w956432 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [w956432] at w967563
  have h1 := mul_le_mul_of_nonneg_left w552452 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left w117693 (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨w105152, ?_⟩
  linarith
