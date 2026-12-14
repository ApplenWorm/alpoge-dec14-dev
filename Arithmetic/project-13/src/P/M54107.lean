module

public import P.M03856
public import P.M92021
public import P.M65924
import P.M20905
import P.M93518

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

def w401674 {C : Type} (r : w879198 C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open w248760 in
theorem w963202 {C C' : Type} {r : w879198 C Unit} {r' : w879198 C' Unit} {r₂ : w879198 (C × C') Unit} {c₀ : C} {w870404 : C'}
    (h₀ : r.v122109 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.v122109 ⟨(), 0⟩ ⟨w870404, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    w401674 r c₀ a v * w401674 r' w870404 a' v' ≤ w401674 r₂ (c₀, w870404) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.w273739
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨w870404, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [w907745, h₀, mul_one]
  have w681963 : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [w907745, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : w928336 ω.M.tow924590 (.pow (ρ × ρ') (ω.K k)) (w190780 ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [w190780, w832545, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (w190780 ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    w127764 ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      w928336 ω.M.tow924590 (.pow (ρ × ρ') (ω.K k)) (w190780 ω k a v a' v' ⊓ w190780 ω k e 1 a' v') =
        w401674 r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [w248743 (T := w190780 ω k a v a' v' ⊔ w190780 ω k e 1 a' v') (by rw [w126415]; exact fin _ _ _ _)
      (w314048 ..) (w314048 ..) le_sup_left le_sup_right, w126415, len, len, len, he, w401674]
    ring
  have four := w102340 (w314048 ω k a v a' v') (w314048 ω k a v e' 1) (w314048 ω k e 1 a' v')
    (w314048 ω k e 1 e' 1) (by rw [w220936, w220936, w126415]; exact fin _ _ _ _)
  rw [w220936, w220936, meet, meet, meet, w681963] at four
  have unit : w190780 (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      v814383 ω k (fun _ : ρ × ρ' => ⟨(c₀, w870404), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [w190780, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have w609275 := len e 1 e' 1
  rw [unit, w832545, he, w681963] at w609275
  rw [unit, w190780, w503060, w609275] at four
  rw [w401674.eq_1 r', w401674.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.w735106) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem w785402 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, v879065 (𝒜 σ)}
    {c₀ : C} {r : w879198 C Unit}, w248760.w178017 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * w401674 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, w401674] using W.v070603 hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.v636127 hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have w586089 := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at w586089
    simp only [Tag.mul] at square
    rw [w586089, NNReal.coe_mul, ← sq] at square
    have w853319 := w963202 W.v433296 W.v433296 mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem w939935 {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, v879065 (𝒜 σ)} {c₀ : C}
    {r : w879198 C Unit} (W : w248760.w178017 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    w401674 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / w401674 r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact w785402 hF h0 h1 k W a v
end powers

theorem w734167 {F : Flat} (hF : F.w735106) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, v879065 (𝒜 σ)} (hu : w305079 (𝒱 : Filter S) u)
    (hb : w900533 F (𝒱 : Filter S) u fun (_ : Unit) σ => v879065.v425603 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).w712604) {r : w879198 C Unit}
    (hr : w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) 1 (w836529 u)
      (fun _ z => v879065.v425603 (𝒜 z.2)) r) (hc : ∀ c, r.w170130 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : w248760.w178017 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := w248760.w607759 r ⟨(), 0⟩ hc a v h0
    rw [W.w820753 hF _ a v c, w248760.w907745, W.v433296] at h
    linarith
  ·
    have bound : w401674 r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (w939935 hF hl.1 hl.2 W _ v).trans_eq (W.w820753 hF _ a v (l * c))
    rw [w401674, W.w820753 hF _ a v c] at bound
    linarith

end w357961.v174784
