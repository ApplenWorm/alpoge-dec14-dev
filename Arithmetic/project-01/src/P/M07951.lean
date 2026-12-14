import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M19314
import P.M39338
import P.M02375
import P.M45036

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem w878078 (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem w277274 {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, w878078] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem w288554 (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, w878078]
  congr 1
  push_cast
  ring

theorem w501144 {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := w431108 (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (w561525.w714227 (1 / n)) (by
    rw [← w561525.w958366, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem w829764 (z : r ≠ 0) (s : w421579 Ω) (s' : w421579 Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : w529675 (Fin g) r, w385834 Ω' (v382633 (w837989 b)) = c' * σ (w385834 Ω (v382633 (w614456 k (w837989 b))) / c))
    {a : w811617 (Fin g)} (ha : r • a ∈ w829584 _) : w385834 Ω' (v382633 a) = c' * σ (w385834 Ω (v382633 (w614456 k a)) / c) := by
  obtain ⟨b, hb⟩ := w524735 z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = w837989 b + l := ⟨a - w837989 b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (w603196 s one_ne_zero).w443008 (w614456 k (w837989 b)) _ (w869704 k hb)
  have p' := (w603196 s' one_ne_zero).w443008 (w837989 b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := w385779 (n := r) (w679007 z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := w663529.w901582 hb hb
  have := w277274 (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + w419095 (w837989 b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, w071180, show (w614456 k l).1 ⬝ᵥ (w614456 k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [w614456], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem w850056 (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : w529675 (Fin g) r → ℂ, w313887 (y · ≠ 0) →
      w273579 ζ (D (g + r)) ⊤ y → w044580 e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), w421579 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : w529675 (Fin g) (R g), σ (w385834 Ω (v382633 (w837989 b)) / c) = w385834 Ω (v382633 (w837989 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, w239205.w140551 (fun t : ℚ => ex t) (fun a => w385834 Ω (v382633 a) / c) σ N U ∧
        ∀ l ∈ w123946.w829584 (Fin g), ∃ l' ∈ w123946.w829584 (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := w353565.H.w637239
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have w669257 : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨w669257, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N w314287 => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) w669257 (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at w669257 h₁ h₂ tor
  have w575353 : R * N ≠ 0 := mul_ne_zero w669257 w314287
  have up : ∀ {m n : ℕ} {a : w811617 (Fin g)}, m ∣ n → m • a ∈ w829584 _ → n • a ∈ w829584 _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := w288554 σ (pow_ne_zero 2 w575353)
  obtain ⟨k', hk'⟩ := w288554 σ.symm (pow_ne_zero 2 w575353)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w669257
  have w087246 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287
  obtain ⟨t, ht⟩ := w501144 (pow_ne_zero 2 w669257) (k := k) (by
    have := w277274 (pow_ne_zero 2 w575353) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := w501144 (pow_ne_zero 2 w669257) (k := k') (by
    have := w277274 (pow_ne_zero 2 w575353) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := w501144 (pow_ne_zero 2 w575353) (k := k' * k) (by
    have := w277274 (pow_ne_zero 2 w575353) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', w090228, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ w575353 _ (fun b => (w661341 ⟨16 * f * N, by rw [hR]; ring⟩ w575353 s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (w534043 w575353 s k' c _)
  replace e := fun a => w829764 w575353 s s' hk' e (a := a)
  have d1 : ∀ a : w811617 (Fin g), w614456 1 a = a := fun a => by simp [w614456]
  have e₁ : ∀ a, R • a ∈ w829584 _ → w385834 Ω' (v382633 a) = c' / c * w385834 Ω (v382633 a) := fun a ha => by
    have := w829764 w669257 s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), w239205.T.w709260 s w669257 (fun _ => w267192 ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, w398963, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • v749107 b + v749107 b' = v382633 (2 • w837989 b + w837989 b') := by
      ext i <;> simp [v382633, v749107, w837989]
    simp only [w242173.K.v821038, v159054, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (w679007 w669257 b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (w679007 two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.w391512 s T u w398963.w443008 w398963.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, w561525.w586524, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := w239205.T.w681900 (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := w239205.T.w118873.1 hx
    exact w239205.T.w118873.2 (by simpa using w398963.int l)
  have v₃ : ∀ l ∈ w829584 _, ∃ l' ∈ w829584 _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := w663529.w495393.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, w663529.w230604.2 ⟨(f : ℤ) • y, rfl⟩, w663529.w055114 ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [v382633, w502884] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := w594927 s 0
  rw [zero_add] at a₂
  have w685942 : d * c' = c := by
    have := w239205.T.w709260 s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have w081994 : ∀ a b : w811617 (Fin g), sym (v382633 a) (v382633 b) = (w419095 a b : ℚ) := fun a b => by
    simp [sym, w419095, v382633, dotProduct]
  refine ⟨U ∘ₗ w614456 k, ⟨fun l hl => v₂ _ (w869704 k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (w614456 k a) (by rw [← map_nsmul]; exact w869704 k ha')
    rw [show w614456 k' (w614456 k a) = w614456 (k' * k) a by simp [w614456, smul_smul, mul_comm],
      w239205.T.w709260 s w575353 (fun _ => w267192 ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, w685942, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := w385779 ha hb
    have := w277274 (pow_ne_zero 2 w575353) hk (t := w419095 a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← w071180] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← w081994, ← w081994, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, w398963.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (w869704 k hl)
    have := w267192 (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end w357067.K.w196953

end
