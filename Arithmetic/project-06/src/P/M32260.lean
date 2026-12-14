module

public import P.M00031
public import P.M68433
public import P.M13680
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped UpperHalfPlane

namespace w114769

private theorem w041994 {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hdisc : A.trace ^ 2 < 4 * l) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro h
  have e : ∀ i j, ((A i j : ℤ) : ZMod p) = (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) i j :=
    fun i j => by rw [← h, Matrix.map_apply]
  have w614099 := e 0 0
  have w704676 := e 0 1
  have w931234 := e 1 0
  have w341140 := e 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero] at w614099 w704676 w931234 w341140
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp w704676
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp w931234
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).mp
    (by push_cast; rw [w614099, w341140, sub_self])
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two] at hdisc
  have w036682 : 4 * (l : ℤ) - (A 0 0 + A 1 1) ^ 2 = (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by
    rw [← hA]
    linear_combination (-(A 0 0 - A 1 1) - p * w) * hw - 4 * A 1 0 * hu - 4 * p * u * hu'
  have hl' : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hl
  have hpos : 0 < (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by rw [← w036682]; linarith
  have hp2 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  have hm : 1 ≤ -(w ^ 2) - 4 * u * u' := by
    have := pos_of_mul_pos_right hpos hp2.le
    omega
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

theorem w049472 {p : ℕ} (hp : p.Prime) {l : ℕ}
    (w159769 : 16 * l ^ 2 < 3 * p) {A₁ A₂ Y : Matrix (Fin 2) (Fin 2) ℤ} (hA₁ : A₁.det = l)
    (hdisc : A₁.trace ^ 2 < 4 * l) {τ₁ τ₂ : ℍ} (hτ : w891620 A₁ τ₁ τ₁) (hY : w891620 Y τ₁ τ₂)
    (w251464 : 3 * Y.det ≤ 4 * l)
    (w359842 : Y * A₁ = A₂ * Y) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (w920820 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, w891620 X₀ τ₁ τ₂ ∧
      (∃ c : ZMod p, c ≠ 0 ∧ X₀.map ((↑) : ℤ → ZMod p) = c • ψ) ∧
      3 * X₀.det ≤ 16 * l ^ 2 * p := by
  classical
  have := Fact.mk hp
  have hl : (1 : ℤ) ≤ l := by
    have : (0 : ℤ) < 4 * l := lt_of_le_of_lt (sq_nonneg _) hdisc
    omega
  have w987086 : (16 * (l : ℤ) ^ 2) < 3 * p := by exact_mod_cast w159769
  have w853981 : 0 < Y.det := hY.1
  have w185478 : Y.det < p := by nlinarith
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map ((↑) : ℤ → ZMod p) = M.map (↑) * N.map (↑) := fun M N => by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod p))
  have w557112 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.map ((↑) : ℤ → ZMod p)).det = ((M.det : ℤ) : ZMod p) := fun M => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have w040100 : 4 * l < p ^ 2 := by
    have h1 : 1 ≤ l := by exact_mod_cast hl
    have w911673 : 6 ≤ p := by nlinarith
    nlinarith
  have hs : ∀ s : ZMod p, A₁.map ((↑) : ℤ → ZMod p) ≠ s • 1 :=
    w041994 hp w040100 hA₁ hdisc
  set w461455 := Y.map ((↑) : ℤ → ZMod p) with w099323
  set w344513 := A₁.map ((↑) : ℤ → ZMod p) with w714395
  set w078340 := A₂.map ((↑) : ℤ → ZMod p) with w477900
  have w519093 : IsUnit w461455.det := by
    rw [isUnit_iff_ne_zero, w099323, w557112]
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have := Int.le_of_dvd w853981 hd
    omega
  have w344711 : w461455 * w344513 = w078340 * w461455 := by rw [w099323, w714395, w477900, ← hmul, ← hmul, w359842]
  obtain ⟨N, hN⟩ : ∃ N, N = w461455⁻¹ * ψ := ⟨_, rfl⟩
  have w212592 : w461455 * N = ψ := by
    rw [hN, ← mul_assoc, Matrix.mul_nonsing_inv _ w519093, one_mul]
  have hcomm : Commute N w344513 := by
    have e : w461455 * (N * w344513) = w461455 * (w344513 * N) := by
      calc w461455 * (N * w344513) = (w461455 * N) * w344513 := (mul_assoc _ _ _).symm
        _ = w078340 * (w461455 * N) := by rw [w212592, w920820]
        _ = (w078340 * w461455) * N := (mul_assoc _ _ _).symm
        _ = (w461455 * w344513) * N := by rw [w344711]
        _ = w461455 * (w344513 * N) := mul_assoc _ _ _
    have e' := congrArg (w461455⁻¹ * ·) e
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ w519093, one_mul] at e'
    exact e'
  obtain ⟨a₀, b₀, hab⟩ := Matrix.w807242 hs hcomm
  have w713276 : ¬(a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h0, h1⟩
    apply hψ
    rw [← w212592, hab, h0, h1]
    simp
  set v : Fin 2 → ℤ := ![(a₀.val : ℤ), (b₀.val : ℤ)] with w895335
  have hcast : ∀ c : ZMod p, (((c.val : ℤ)) : ZMod p) = c := fun c => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have w573381 : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1) := by
    rintro ⟨h0, h1⟩
    apply w713276
    have e0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    simp only [w895335, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] at e0 e1
    exact ⟨e0, e1⟩
  set s := Nat.sqrt p with w333378
  have w217862 : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have w344415 : s * s ≤ p := Nat.sqrt_le p
  have hslt : s < p := Nat.sqrt_lt_self hp.one_lt
  have w725415 := Int.w301804 hp v (fun _ => s)
  obtain ⟨x, hx⟩ : (Finset.filter (fun x : Fin 2 → ℤ => x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0)
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(s : ℤ)) s)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    simp only [h0, zero_add, mul_one] at w725415
    omega
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨w046396, hx0, hxv⟩ := hx
  obtain ⟨k, hk⟩ := (Int.w923959 hp w573381 x).mpr hxv
  have w881811 : ∀ i, (x i : ZMod p) = (k : ZMod p) * ((v i : ℤ) : ZMod p) := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hk i)
    push_cast at this
    exact sub_eq_zero.mp this
  have w532320 : (x 0 : ZMod p) = (k : ZMod p) * a₀ := by
    rw [w881811 0]; simp [w895335]
  have w578897 : (x 1 : ZMod p) = (k : ZMod p) * b₀ := by
    rw [w881811 1]; simp [w895335]
  have habs : ∀ i, |x i| ≤ s := fun i => abs_le.mpr (Finset.mem_Icc.mp (w046396 i))
  have w895601 : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hx0
    ext i
    have hi : (x i : ZMod p) = 0 := by rw [w881811 i, h0, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt (habs i) (by exact_mod_cast hslt))
  set a := x 0 with w112074
  set b := x 1 with w749989
  have hsq : ∀ i, x i ^ 2 ≤ p := fun i => by
    have h1 := abs_le.mp (habs i)
    have h2 : ((s * s : ℕ) : ℤ) ≤ p := by exact_mod_cast w344415
    push_cast at h2
    nlinarith [h1.1, h1.2]
  have w158765 : a ^ 2 ≤ p := hsq 0
  have hb2 : b ^ 2 ≤ p := hsq 1
  have w110892 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  set M : Matrix (Fin 2) (Fin 2) ℤ := a • 1 + b • A₁ with hM
  set t := A₁.trace with ht
  have w262441 : ∀ i j, M i j = (if i = j then a else 0) + b * A₁ i j := fun i j => by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> ring
  have w513502 : M 0 0 = a + b * A₁ 0 0 := by rw [w262441]; simp
  have w309609 : M 0 1 = b * A₁ 0 1 := by rw [w262441]; simp
  have w741977 : M 1 0 = b * A₁ 1 0 := by rw [w262441]; simp
  have w957858 : M 1 1 = a + b * A₁ 1 1 := by rw [w262441]; simp
  have w584815 : M.det = a ^ 2 + a * b * t + b ^ 2 * l := by
    rw [← hA₁, ht, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, w513502, w309609,
      w741977, w957858]
    ring
  have w759487 : 4 * (a ^ 2 + a * b * t + b ^ 2 * l) =
      (2 * a + b * t) ^ 2 + b ^ 2 * (4 * l - t ^ 2) := by
    ring
  have w332728 : 0 < M.det := by
    rw [w584815]
    by_cases w055743 : b = 0
    · have ha0 : a ≠ 0 := w110892.resolve_right (not_not.mpr w055743)
      rw [w055743]
      have : 0 < a ^ 2 := by positivity
      linarith
    · have h1 : 0 < b ^ 2 * (4 * l - t ^ 2) := mul_pos (by positivity) (sub_pos.mpr hdisc)
      have h2 : 0 ≤ (2 * a + b * t) ^ 2 := sq_nonneg _
      linarith
  have w227398 : M.det ≤ 4 * l * p := by
    rw [w584815]
    have h0 : 4 * (a * b * t) ≤ 4 * a ^ 2 + b ^ 2 * t ^ 2 := by
      have e : (2 * a - b * t) ^ 2 = 4 * a ^ 2 - 4 * (a * b * t) + b ^ 2 * t ^ 2 := by ring
      linarith [sq_nonneg (2 * a - b * t)]
    have h1 : b ^ 2 * t ^ 2 ≤ b ^ 2 * (4 * l) := mul_le_mul_of_nonneg_left hdisc.le (sq_nonneg b)
    have h2 : b ^ 2 * (l : ℤ) ≤ p * l := mul_le_mul_of_nonneg_right hb2 (by positivity)
    have h3 : (p : ℤ) ≤ p * l := le_mul_of_one_le_right (by positivity) hl
    linarith
  refine ⟨Y * M, ⟨?_, ?_⟩, ⟨(k : ZMod p), w895601, ?_⟩, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos w853981 w332728
  · obtain ⟨-, w594193⟩ := hY
    obtain ⟨-, hτ2⟩ := hτ
    have hX : ∀ i j, (Y * M) i j = Y i 0 * M 0 j + Y i 1 * M 1 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hX, hX, hX, hX, w513502, w309609, w741977, w957858]
    push_cast
    linear_combination ((b : ℂ) * A₁ 1 0 * τ₁ + (a + b * A₁ 1 1)) * w594193 +
      (b : ℂ) * (Y 0 0 - Y 1 0 * τ₂) * hτ2
  · have hMb : M.map ((↑) : ℤ → ZMod p) = (k : ZMod p) • N := by
      rw [hab]
      ext i j
      rw [Matrix.map_apply, w262441, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, w714395, Matrix.map_apply]
      push_cast
      rw [w532320, w578897]
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    rw [hmul, hMb, Matrix.mul_smul, w212592]
  · rw [Matrix.det_mul]
    calc 3 * (Y.det * M.det) = 3 * Y.det * M.det := by ring
      _ ≤ 4 * l * M.det := mul_le_mul_of_nonneg_right w251464 w332728.le
      _ ≤ 4 * l * (4 * l * p) := mul_le_mul_of_nonneg_left w227398 (by positivity)
      _ = 16 * l ^ 2 * p := by ring

end w114769
