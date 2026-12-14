module

public import P.M91504
public import P.M55734
public import P.M49769

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w766061
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w920300.w541013

variable {D : Type} [Fintype D] [DecidableEq D]

def w770687 (q s : ℕ) : w778835 D q × w778835 D s ≃ w778835 D q × w778835 D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem w121644 {q s : ℕ} [NeZero q] [NeZero s] {X : w131897 → w778835 D q} {Y : w131897 → w778835 D s}
    (h : w369767 (v908891 X Y)) : w369767 (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := w523873 h (w770687 q s)
  exact w812984 (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem w465166 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : w778835 D s) (j : D) :
    bs.repr (w883580.Field.w136914 bs x) j = ((x j).val : ℤ) := by
  unfold w883580.Field.w136914
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem w853995 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : w778835 D q) (d : w778835 D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = w251105 bs x (-(w883580.Field.w136914 bs d)) := by
  funext j
  simp [w251105, w909024, w465166, sub_eq_add_neg]

theorem w547326 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L) {m r q : ℕ}
    (hS : E.v886155 m r q) (hc : 1 ≤ E.w229224) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, w665466⟩, w643445⟩, -⟩ := E.w654594
  obtain ⟨-, -, w874779, w691213, -⟩ := w643445
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ w857782 (by omega)) w874779
  have w814361 : 0 < E.g.β := by linarith
  have w813904 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ w813904 (by omega)) w691213
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    simpa [w541013.Υ, w541013.P] using this
  have w280692 : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.w982104
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have w462571 := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [w541013.P] using w462571)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have w895930 : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have w551961 : 0 ≤ E.sc.τ := E.sc.w282656.le
  have w271717 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have w578897 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul w665466 w271717 (by positivity) w551961
  have w053627 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have w809222 : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have w963490 : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have w911673 : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end w920300.w541013.w766061

end
