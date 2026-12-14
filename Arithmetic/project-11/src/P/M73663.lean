module

public import P.M79506
import P.M48901

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492

theorem w094819 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : w478944 n n' x) (a b : ℝ≥0) :
    w225675 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = w225675 x ^ 2 + 2 * (a - b) * w530770 x n + (a - b) ^ 2 * w225675 n ^ 2 := by
  have hn : w478944 n n' (a • n) := (w216329 h).smul a
  have h₁ : w530770 (x ⊞₂ a • n) n + w530770 (x ⊞₂ a • n) n' = 0 := w478944.box h hx hn
  have h₂ := w478944.w772878 h hx hn
  rw [w659468, w206583, w044525, w044525 n x] at h₂
  rw [w909958, w909958, w889675, w889675, w659468, w659468, (w098175 h).1,
    show w530770 (x ⊞₂ a • n) n' = -(w530770 x n + a * w225675 n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → w559729 M} {n n' : w559729 M}

omit [Infinite K] in
theorem w083920 (h : w560912.w880964 n n') {x : w559729 M} : w560912.w746031 n n' x ↔ w478944 n n' x := h.w584887 x
omit [Infinite K] in
theorem w309608 (h : w560912.w880964 n n') : w560912.w880964 n' n := (w661912 _ _).trans h

theorem w588833 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (s) :
    w530770 (w926984 p N z s) n = ∑ v ∈ N, w530770 (z v) n := by
  have h₁ := w269580 p N z s n
  have h₂ := w269580 p N z s n'
  have h₃ := h.w572674 (w926984 p N z s)
  have h₄ : ∑ v ∈ N, w530770 (z v) n + ∑ v ∈ N, w530770 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v w573381 => (h.w584887 _).1 (hk v w573381)
  linarith

theorem w901885 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    w225675 (w926984 p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = w225675 (w926984 p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, w530770 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * w225675 n ^ 2 := by
  have hk' : ∀ v ∈ N, w560912.w746031 n' n (z v ⊞₂ a v • n) := fun v w573381 => (w083920 (w309608 h)).2
    (w478944.box h ((w083920 h).1 (hk v w573381)) ((w216329 h).smul _)).symm
  rw [w406516 p N _ s (w309608 h) hk' b, w406516 p N z s h hk a,
    w094819 h ((w083920 h).1 (w275538 p N z s h hk)), w588833 h hk]

section w533431
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem w569077 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem w751799 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v w573381 => ite_eq_right (Finset.ne_of_mem_erase w573381), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem w313139 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    w225675 (w926984 p N z s) ≤ ∑ v ∈ N.erase a, w225675 (z v ⊞₂ c • n) := by
  set u : OnePoint K → w559729 M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, w560912.w746031 n n' (u v) := fun v w573381 => (w083920 h).2 <| by
    simp only [hu]
    split_ifs
    exacts [w858241 _ _, w478944.box h ((w083920 h).1 (hk v w573381)) ((w216329 h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v w573381
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (w478944.v193183 (w586972 h c) (x := z v) (((w083920 h).1 (hk v w573381)).v391426 c)).symm
  have h₁ := w901885 (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← w771558 p N z _ s e, w569077 ha, w751799 ha, hc] at h₁
  have h₂ : w225675 (w926984 p N z s) = w225675 (w926984 p N u s) :=
    (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (by simpa using h₁)
  refine h₂.trans_le ((w575052 p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, w986523, zero_add]
  exact Finset.sum_congr rfl fun v w573381 => congrArg w225675 (ite_eq_right (Finset.ne_of_mem_erase w573381))

theorem w654707 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, w225675 (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → w530770 (z v) (z v') = t) (s) :
    w225675 (w926984 p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := w322504.w528901 M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := w313139 (p := p) (z := fun v => d.w392085 (z v)) hd.w224517 (fun v _ => hd.w990904 _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have w038678 : ∀ v ∈ N.erase a, w225675 (d.w392085 (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.w392085 (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v w573381
    have w974297 := Finset.mem_of_mem_erase w573381
    rw [w909958, w889675, w659468, hd.w360990, w305770, w305770, mul_pow, hm v w974297, hm a ha,
      ht v w974297 a ha (Finset.ne_of_mem_erase w573381)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have w367731 : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (w038678 b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v w573381 => by rw [hr, ← w038678 v w573381, Real.sqrt_sq (w603083 _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc w225675 (w926984 p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (w603083 _) ((w957143 p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, w367731]; field_simp

theorem w890554 (h : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (h0 : ∀ v ∈ N, w530770 (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    w225675 (w926984 p N y s) ^ 2 = w225675 (w926984 p N z s) ^ 2 + (N.card - 2) ^ 2 * w225675 n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v w573381
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v w573381 hva]
  rw [w771558 p N y _ s e, w901885 h hk, w569077 ha, w751799 ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end w533431

omit [Infinite K] in
theorem w850387 (hM : M.v296260 = 1) {b b' : w559729 M} (h : w560912.w880964 b b') :
    ∃ (M' : w322504.{0} K) (φ : M.tov747052.Hom M'.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A)
      (c : w322504.w976979 M M'), w322504.w344565 c b (w322504.w842033 φ hφ b') ∧
        ∀ x, w560912.w746031 b b' x → c.w392085 x = w322504.w842033 φ hφ x := by
  let a : w696799 PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, w169061 _ _ := rfl, w884161 _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, w553964 _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := w690321 (v011500.w767405 ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.w553964 Unit, c.tow976979, h₁, h₂⟩

theorem w895209 (hM : M.v296260 = 1) {m : ℝ} (hy : w435863 N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, w530770 (z v) (y v') = 0) (s) :
    w225675 (w926984 p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ w225675 (w926984 p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.w224517 a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := w850387 hM ho
  have w776711 : ∀ v ∈ N, w560912.w746031 (y a) (y b) (z v) := fun v w573381 =>
    (ho.w584887 _).2 (by rw [h0 v w573381 a ha, h0 v w573381 b hb, add_zero])
  have w032096 : c.w392085 (y a) = w322504.w842033 φ hφ (y a) := hi _ ((w083920 ho).2 (w216329 ho))
  have w321856 : ∀ v ∈ N, v ≠ a → c.w392085 (y v) = w322504.w842033 φ hφ (y b) := fun v w573381 hva => by
    have hav := hy.w224517 a ha v w573381 hva.symm
    have h₁ := (w871867 hc hav ((w083920 hav).2 (w216329 hav))).1
    exact hc.w224517.v193183 (hc.w990904 _) ((w083920 hc.w224517).2 (w216329 (w309608 hc.w224517)).symm)
      (Eq.trans (w309608 h₁) (Eq.symm (w309608 hc.w224517)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.w392085 (y v) = w322504.w842033 φ hφ (y u) →
      c.w392085 (z v ⊞₂ y v) = w322504.w842033 φ hφ (z v) ⊞₂ w322504.w842033 φ hφ (y u) := fun v w573381 u hu e => by
    rw [w739792 c (by rw [hi _ (w776711 v w573381), e, w314965, h0 v w573381 u hu, h0 v w573381 v w573381]), hi _ (w776711 v w573381), e]
  have h₁ := w890554 (p := p) (z := fun v => w322504.w842033 φ hφ (z v)) (y := fun v => c.w392085 (z v ⊞₂ y v))
    ((w253856 φ hφ).2 ho) (fun v w573381 => (w391645 φ hφ).2 (w776711 v w573381))
    (fun v w573381 => (w314965 φ hφ _ _).trans (h0 v w573381 a ha)) ha (box a ha a ha w032096)
    (fun v w573381 hva => box v w573381 b hb (w321856 v w573381 hva)) s
  rw [w761758, w438667, w438667, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (w603083 _) (w957143 p N _ s c s) 2

end w357961.w080701
