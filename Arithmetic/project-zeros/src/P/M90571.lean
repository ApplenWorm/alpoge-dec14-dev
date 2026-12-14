module

public import P.M27540
public import P.M99968
public import P.M44548
public import P.M65867
public import P.M22305
public import P.M70436
public import P.M39365
public import P.M39982
public import P.M94311

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w903466 w357961.w560388 w357961.w560388.w248723
open w357961.w080701 (w702044 w617383)

variable {p : ℕ} [Fact p.Prime]

private theorem w519204 (D e : ℕ) (t : w702044 p) : w945090 (D + e) t ^ p ^ e = w945090 D t := by
  apply (iterateFrobeniusEquiv (w702044 p) p D).injective
  conv_rhs => rw [w945090, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (w702044 p) p (D + e)).apply_symm_apply t]
  simp only [w945090, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem w996419 (D e : ℕ) (a : ℝ) :
    w037675 p (D + e) (a + 1 / (p : ℝ) ^ D) = w037675 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold w037675
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def w952829 {K : Type} [Field K] {M : w322504.{0} K} (N : w816164 M) (p D : ℕ) (u : (v879065 M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, w481656 φ ∧ w949109 p D φ ∧ u.1 = N.v688623 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : w322504.{0} K} {N : w816164 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem w952829.v308409 {u : (v879065 M)ˣ} (h : w952829 N p D u) : w952829 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, w816164.v688623, w816164.v688623, ← w409202 (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← w165171 (C := N.v205952)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem w952829.w305471 {u : (v879065 M)ˣ} (h : w952829 N p D u) {c : ℝ} {y : M.F} (hy : N.v286093 p D c y) :
    w623087 (w287216 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', w229796, hu'⟩ := w952829.v308409 ⟨φ, hs, hper, hu⟩
  refine w117696.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [w229796 a]
end Periodic

section w731238
variable {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

private theorem w704034 (D e : ℕ) (s : (w702044 p)ˣ) :
    w952829 (X.w110838 0) p D (((X.w110838 0).tor p D (s ^ p ^ e))⁻¹ * (X.w110838 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (w037675 p (D + e) a - ((p ^ e : ℕ) : ℤ) * w037675 p D a),
    ((w481656.v902640 (measurable_id.mul_const _).floor).map₂ (w481656.v902640 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := w996419 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [w996419, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, w816164.w808315, w816164.w808315, w816164.v688623, w816164.v688623, ← w409202]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (w481656.v902640 (measurable_id.mul_const _).floor).map _
    · exact (w481656.v902640 (measurable_id.mul_const _).floor).map _

private theorem w124591 (D e : ℕ) (w : w617383 p m) (t : w702044 p) : ∃ u : (v879065 Ω)ˣ, w952829 (X.w110838 0) p D u ∧
    X.w868153 0 w (D + e) (w945090 (D + e) t) = w287216 u⁻¹ * X.w868153 0 w D (w945090 D t) * w287216 u := by
  by_cases ht : w945090 (D + e) t = 0
  · have ht' : w945090 D t = 0 := by rw [← w519204 D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, w481656.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (w165171 (C := (X.w110838 0).v205952)).symm
    · rw [ht, ht', w951076, w951076, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : w945090 D t ≠ 0 := by
      rw [← w519204 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, w519204])
    refine ⟨_, w704034 X D e s, ?_⟩
    simp only [w248723.w868153, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem w922997 (D : ℕ) (l : w617383 p m × w702044 p) (u : List (w617383 p m × w702044 p)) :
    X.w857491 D (w270168 D (l :: u)) = X.w868153 0 l.1 D (w945090 D l.2) • X.w857491 D (w270168 D u) := by
  simp only [w857491, w942977, w270168, List.map_cons, List.prod_cons, mul_smul]

private theorem w518505 (u : List (w617383 p m × w702044 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.w110838 0).v286093 p D c (X.w857491 D (w270168 D u)) := by
  obtain ⟨c, hc⟩ := X.w557718 (u.map fun l => (l.1, fun k : ℕ => w945090 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.v662648 (u.map fun l => (l.1, fun k : ℕ => w945090 k l.2)) D D = X.w857491 D (w270168 D u) := by
    simp only [v662648, w351584.at, w270168, List.map_map]
    rfl
  exact e ▸ hD D

private theorem w560925 : w909774 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact w623087.v419109 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := w518505 X u
    obtain ⟨c₂, h₂⟩ := w518505 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, w573381, hg⟩ := w124591 X D e l.1 l.2
    rw [w922997] at h₂ ⊢
    rw [w922997, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (w573381.w305471 (h₁.w305471 hxy)).trans hxy.symm
    have n₃ : w623087 (X.w868153 0 l.1 D (w945090 D l.2) • w287216 v • X.w857491 (D + e) (w270168 (D + e) u))
        (X.w868153 0 l.1 D (w945090 D l.2) • X.w857491 D (w270168 D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := w573381.v308409.w305471 (h₂.w305471 n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end w731238

theorem w258775 : w398661 := fun _ _ _ _ _ X _ => w560925 X

end w920300.w296662.w565755
