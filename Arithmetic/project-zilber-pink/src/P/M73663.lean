module
public import P.M79506
import P.M48901
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492

theorem w094819 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (a b : ℝ≥0) : w225675 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      w225675 x ^ 2 + 2 * (a - b) * w530770 x n + (a - b) ^ 2 * w225675 n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := w098175 h
  have hn' : w478944 n n' n' := (w216329 (by rw [w661912]; exact h)).symm
  have e := w478944.w828581 (w586972 h a) (hx.v391426 a) (hn'.v391426 a)
  have hxn : w530770 x n' = -w530770 x n := by unfold w478944 at hx; linarith
  rw [w659468, w044525 n' n, h2, w044525 n' x, hxn] at e
  rw [w909958, w909958, w889675, w889675, w659468, w659468, w044525 _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → w559729 M} {n n' : w559729 M}

omit [Infinite K] in
theorem w083920 (h : w560912.w880964 n n') {x : w559729 M} : w560912.w746031 n n' x ↔ w478944 n n' x :=
  h.w083920
omit [Infinite K] in
theorem w309608 (h : w560912.w880964 n n') : w560912.w880964 n' n := h.symm

theorem w588833 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (s) :
    w530770 (w926984 p N z s) n = ∑ v ∈ N, w530770 (z v) n := by
  have hp := h.w083920.1 (w275538 p N z s h hk)
  have h3 : ∑ v ∈ N, w530770 (z v) n + ∑ v ∈ N, w530770 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v w573381 => h.w083920.1 (hk v w573381)
  unfold w478944 at hp; linarith [w269580 p N z s n, w269580 p N z s n']

theorem w901885 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    w225675 (w926984 p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = w225675 (w926984 p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, w530770 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * w225675 n ^ 2 := by
  have hk' : ∀ v ∈ N, w560912.w746031 n' n (z v ⊞₂ a v • n) := fun v w573381 =>
    (h.w867545 (hk v w573381) (h.w426290 h.w472739 (a v))).symm
  rw [w406516 p N _ s h.symm hk' b, w406516 p N z s h hk a,
    w094819 h (h.w083920.1 (w275538 p N z s h hk)), w588833 h hk]

section w533431
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem w569077 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem w751799 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v w573381 =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase w573381]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem w313139 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    w225675 (w926984 p N z s) ≤ ∑ v ∈ N.erase a, w225675 (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, w560912.w746031 n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v w573381 =>
    (h.w867545 (hk v w573381) (h.w426290 h.w472739 _)).symm
  have e := w406516 p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [w751799 ha c] using hc)
  rw [w406516 p N z s h hk, w569077 ha, hw, one_smul, one_smul,
    h.w527326 (w275538 p N z s h hk)] at e
  rw [← e]; refine (w575052 p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', w360789, one_smul, h0, w986523, zero_add]
  exact Finset.sum_congr rfl fun v w573381 => by simp [Finset.ne_of_mem_erase w573381, w360789]

theorem w654707 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, w225675 (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → w530770 (z v) (z v') = t) (s) :
    w225675 (w926984 p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := w322504.w528901 M (z a)
  have w190203 : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have w173639 : (q : ℝ) * c = 1 := by simp [c, w190203.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, w225675 (d.w392085 (z v) ⊞₂ c • d.w392085 (z a)) ^ 2 = X := fun v w573381 => by
    obtain ⟨hva, w573381⟩ := Finset.mem_erase.1 w573381
    rw [w909958, w889675, w659468, d.w785356, d.w785356, g.w360990, mul_pow, hm a ha,
      hm v w573381, ht v w573381 a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (w957143 p N z s d s).trans (w313139 (z := fun v => d.w392085 (z v)) g.w224517
    (fun v _ => g.w990904 _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using w173639) s)
  rw [Finset.sum_congr rfl fun v w573381 =>
    show w225675 _ = √X by rw [← hsq v w573381, Real.sqrt_sq (w603083 _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc w225675 (w926984 p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (w603083 _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * w173639

theorem w890554 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v))
    (h0 : ∀ v ∈ N, w530770 (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    w225675 (w926984 p N y s) ^ 2 = w225675 (w926984 p N z s) ^ 2 + (N.card - 2) ^ 2 * w225675 n ^ 2 := by
  have e := w901885 (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [w569077 ha, w751799 ha, Finset.sum_eq_zero h0] at e
  rw [w771558 p N y _ s fun v w573381 => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, w360789]
  · simp [hy v w573381 hva, hva, w360789]

end w533431
omit [Infinite K] in
theorem w850387 (hM : M.v296260 = 1) {b b' : w559729 M} (h : w560912.w880964 b b') :
    ∃ (M' : w322504.{0} K) (φ : M.tov747052.Hom M'.tov747052)
      (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A)
      (c : w322504.w976979 M M'), w322504.w344565 c b (w322504.w842033 φ hφ b') ∧
        ∀ x, w560912.w746031 b b' x → c.w392085 x = w322504.w842033 φ hφ x := by
  let a : w696799 Unit M :=
    { hom := fun _ => v747052.Hom.v011996 _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      w553964 := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := w690321 (⟨M, a, hM⟩ : v011500 K Unit).w767405 b b' h
    (fun _ => w696799.w312175 _) fun _ => w696799.w312175 _
  exact ⟨_, E.i.hom, E.i.w553964 Unit, c.tow976979, hg, hk⟩

theorem w895209 (hM : M.v296260 = 1) {m : ℝ} (hy : w435863 N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, w530770 (z v) (y v') = 0) (s) :
    w225675 (w926984 p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      w225675 (w926984 p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := w850387 hM (hy.w224517 a ha b hb hab)
  have w484628 : ∀ x, w530770 (c.w392085 x) (c.w392085 (y a)) + w530770 (c.w392085 x) (w322504.w842033 φ hφ (y b)) = 0 := fun x =>
    hg.w224517.w083920.1 (hg.w990904 x)
  have w333658 : ∀ v ∈ N, w530770 (c.w392085 (z v)) (c.w392085 (y a)) = 0 := fun v w573381 => by
    rw [hg.w360990, h0 v w573381 a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.w392085 (y v) = w322504.w842033 φ hφ (y b) := fun v w573381 hva => by
    have e1 := hg.w360990 (y v)
    rw [w044525 (y v), (w098175 (hy.w224517 a ha v w573381 (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := w484628 (y v)
    have w694113 : w225675 (w322504.w842033 φ hφ (y b)) = m := by rw [(w098175 hg.w224517).1, c.w785356, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [v758105, c.w785356, hy.norm v w573381, w694113]; linarith
  have e := w890554 (p := p) (z := fun v => c.w392085 (z v))
    (y := fun v => c.w392085 (z v ⊞₂ y v)) hg.w224517 (fun v _ => hg.w990904 _) w333658 ha
    (c.w939713 (hg.w360990 (z a))) (fun v w573381 hva => by
      rw [c.w939713, hyv v w573381 hva]; rw [hyv v w573381 hva, h0 v w573381 v w573381]
      linarith [w484628 (z v), w333658 v w573381]) s
  rw [w771558 p N _ (fun v => w322504.w842033 φ hφ (z v)) s fun v w573381 => hc _
      ((hy.w224517 a ha b hb hab).w083920.2 (by simp [w478944, h0 v w573381 a ha, h0 v w573381 b hb])),
    w761758, w438667, c.w785356, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (w603083 _) (w957143 p N _ s c s) 2).trans e.le

end w357961.w080701
