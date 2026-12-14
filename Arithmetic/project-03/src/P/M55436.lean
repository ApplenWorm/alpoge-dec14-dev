module
public import P.M26651
public import P.M24649
public import P.M44222
public import P.M40513
public import P.M92482

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w059665 (M : ℕ) [NeZero M] : Equiv.Perm (w935068 (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma w042045 {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma w238428 {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma w767227 (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma w405691 {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have w110434 : 4 * m / 4 = m := by omega
  rw [h2, w110434] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma w045309 {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem w814283 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : w935068 (g + 1) M}
    {s : w935068 (g + 1) 2} (h : w804087 c s) : w804087 (w059665 M c) (w059665 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [w059665, Equiv.coe_fn_mk, Function.update_self, w767227]
      exact w405691 (NeZero.pos M) h4 (s.2 0).isLt (w042045 _) (h 0).2
    · simpa [w059665] using (h 0).1
  · simpa [w059665, Function.update_of_ne hj] using h j

theorem w014998 {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : w935068 (g + 1) M}
    (h : w319653 c c') : w319653 (w059665 M c) (w059665 M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [w059665, Equiv.coe_fn_mk, Function.update_self]
      rw [w045309 h2 (w042045 _), w045309 h2 (w042045 _)]
      exact (h 0).2
    · simpa [w059665] using (h 0).1
  · simpa [w059665, Function.update_of_ne hj] using h j

private lemma w844972 (M a b k : ℕ) [NeZero M] :
    w794249 M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [w794249, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma w839552 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    w990612 τ (t • v) = t • w990612 τ v := by
  funext i
  simp only [w990612, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def w010638 {M : ℕ} (c : w935068 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def w715556 {M : ℕ} (c : w935068 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma w968017 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) (c : w935068 (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    w909634 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      w313589 τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        w909634 0 (w452761 τ) (fun j => (w010638 c j : ℝ) / M)
          (fun j => w990612 τ ζ j + (w715556 c j : ℂ) / M) := by
  have h := w757687 hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (w010638 c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [w010638, neg_div]
    · simp [w010638, Function.update_of_ne hj]
  have w694113 : (fun j => w990612 τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => w990612 τ ζ j + (w715556 c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [w715556]
    · simp [w715556, Function.update_of_ne hj]
  rw [e1, h, e2, w694113]

private lemma w298068 {M : ℕ} [NeZero M] (c : w935068 (g + 1) M)
    (c' : w935068 (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ w010638 c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ w715556 c j [ZMOD M]) :
    c' = w059665 M c := by
  refine Prod.ext (funext fun j => w238428 ?_) (funext fun j => w238428 ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [w010638, w059665] using (w042045 (c.2 0)).symm
    · simp [w010638, w059665, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [w715556, w059665]
    · simp [w715556, w059665, Function.update_of_ne hj]

private lemma w711506 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) :
    w137641 (w452761 τ) := by
  have w551961 : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← w991188 w551961]
  exact w707137 w245621 hτ

private lemma w500632 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem w869505 {M : ℕ} [NeZero M] :
    ∃ e : w935068 (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, w137641 τ → ∀ c,
      w970752 0 M τ 0 c =
        w794249 M ^ e c * w313589 τ * w970752 0 M (w452761 τ) 0 (w059665 M c) ∧
      ∀ j, w970752 {j} M τ 0 c = w794249 M ^ e c * w313589 τ *
        ∑ k, w990612 τ (Pi.single j 1) k * w970752 {k} M (w452761 τ) 0 (w059665 M c) := by
  have hx := fun c : w935068 (g + 1) M =>
    w993475 (NeZero.pos M) (w010638 c) (w715556 c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = w059665 M c := fun c => w298068 c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := w968017 hτ c 0
    have w573381 : w990612 τ 0 = 0 := by
      funext i
      simp [w990612]
    rw [w573381, heq c 0 (w452761 τ) 0, hc'] at h
    rw [w970752, h, w844972, w970752]
    simp
    ring
  · have hτ' := w711506 hτ
    have hf := w411228 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := w411228 0 hτ' (fun i => (w010638 c i : ℝ) / M)
      (fun i => (w715556 c i : ℂ) / M) (w990612 τ (Pi.single j 1)) 0
    have hh := ((w500632 τ (Pi.single j 1)).mul hH).const_mul (w313589 τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have w990265 : (fun t : ℂ => w909634 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => w313589 τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            w909634 0 (w452761 τ) (fun i => (w010638 c i : ℝ) / M)
              ((fun i => (w715556 c i : ℂ) / M) + t • w990612 τ (Pi.single j 1))) := by
      funext t
      have h := w968017 hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (w715556 c i : ℂ) / M) + t • w990612 τ (Pi.single j 1) =
          fun i => w990612 τ (t • Pi.single j 1) i + (w715556 c i : ℂ) / M := by
        funext i
        rw [w839552]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [w990265] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, w909634 {x} (w452761 τ) (fun i => (w010638 c i : ℝ) / M)
        (fun i => (w715556 c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * w970752 {x} M (w452761 τ) 0 (w059665 M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : w970752 {j} M τ 0 c = w909634 {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [w970752]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [w844972]
    push_cast
    ring

end w439130.w611278
