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

def w401674 {C : Type} (r : w879198 C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open w248760 in
theorem w963202 {C C' : Type} {r : w879198 C Unit} {r' : w879198 C' Unit} {r₂ : w879198 (C × C') Unit}
    {c₀ : C} {w870404 : C'}
    (h₀ : r.v122109 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.v122109 ⟨(), 0⟩ ⟨w870404, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    w401674 r c₀ a v * w401674 r' w870404 a' v' ≤
      w401674 r₂ (c₀, w870404) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.w273739
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      w928336 Z.M.tow924590 (v747052.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (w190780 Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [w190780, w832545]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      w928336 Z.M.tow924590 (v747052.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (w190780 Z ⟨(), 0⟩ a v b' w' ⊓
          w190780 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        w401674 r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (w190780 Z ⟨(), 0⟩ a v b' w' ⊔
        w190780 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (v747052.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [w126415]; exact w127764 _ _ _ _
    rw [w248743 hT (w314048 _ _ _ _ _ _) (w314048 _ _ _ _ _ _) le_sup_left
      le_sup_right, w126415, hK, hK, hK, w907745 r, h₀, w401674]
    ring
  have hd : w190780 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨w870404, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      v814383 Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, w870404), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [w190780, Tag.mul, Matrix.one_kronecker_one]
  have w206190 := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨w870404, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, w832545, w907745 r, w907745 r', h₀, h₀'] at w206190
  have h4 := w102340 (M := Z.M.tow924590) (w314048 Z ⟨(), 0⟩ a v a' v')
    (w314048 Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨w870404, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (w314048 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (w314048 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨w870404, 0⟩) 1)
    (by rw [w220936, w220936, w126415]; exact w127764 _ _ _ _)
  rw [hL, hL, w220936, w220936, hL, hd, w190780, w503060, w206190, w907745 r', h₀'] at h4
  simp only [w401674, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.w735106) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem w785402 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, v879065 (𝒜 σ)}
    {c₀ : C} {r : w879198 C Unit}, w248760.w178017 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * w401674 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [w401674] using W.v070603 hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.v636127 hF
    have hα := w963202 W.v433296 W.v433296 hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem w939935 {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, v879065 (𝒜 σ)} {c₀ : C}
    {r : w879198 C Unit} (W : w248760.w178017 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    w401674 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [w785402 hF h0 h1 k W a v]
end powers

theorem w734167 {F : Flat} (hF : F.w735106) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, v879065 (𝒜 σ)}
    (hu : w305079 (𝒱 : Filter S) u)
    (hb : w900533 F (𝒱 : Filter S) u fun (_ : Unit) σ => v879065.v425603 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).w712604) {r : w879198 C Unit}
    (hr : w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) 1 (w836529 u)
      (fun _ z => v879065.v425603 (𝒜 z.2)) r) (hc : ∀ c, r.w170130 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : w248760.w178017 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := w248760.w607759 r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    w939935 hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.w820753 hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = w314287
    at hN hle ⊢
  simp only [w401674, hN] at key
  rw [hN, w248760.w907745, W.v433296, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * w314287) (𝓝[>] 0) (𝓝 w314287) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * w314287).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end w357961.v174784
