module
public import P.M16869
public import P.M89042
public import P.M54439
public import P.M37527
public import P.M54797
public import P.M26455

@[expose] public section

noncomputable section
namespace w439130.V.v801307.w962366
open NumberField Module
open w439130.v896959 (w168457 w627752)

theorem w554632 : w435419 :=
  w075357 w161535 w415784 w625975 w951550

theorem w796135 (n : ℤ) : 0 ≤ v023688 n := Real.log_nonneg (le_max_left _ _)

theorem w553513 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (v023688 n) := by
  unfold v023688
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem w089074 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : v023688 m ≤ v023688 n := by
  unfold v023688
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem w850587 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : v023688 n ≤ Real.log B := by
  unfold v023688
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem w291279 (m n : ℤ) : v023688 (m * n) ≤ v023688 m + v023688 n := by
  unfold v023688
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem w154764 {w : ℕ} (hw : 1 ≤ w) : v023688 (w : ℤ) = Real.log w := by
  unfold v023688
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (w727006 : w291650) {F : Type} [Field F] [NumberField F]
include w727006

theorem w421693 : 1 ≤ w627752 F := (w727006 F).1

theorem w137327 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := ((w727006 F).2 x y).1

theorem w608365 (x y : 𝓞 F) : w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 := ((w727006 F).2 x y).2.1

theorem w223511 (x : 𝓞 F) : w168457 (-x) = w168457 x := ((w727006 F).2 x x).2.2.1

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x := ((w727006 F).2 x x).2.2.2.1

theorem w249476 (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y :=
  ((w727006 F).2 x y).2.2.2.2.1 hy

theorem w763320 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((w727006 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem w337652 (n : ℤ) : w168457 (n : 𝓞 F) = v023688 n := ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem w214858 : w168457 (0 : 𝓞 F) = 0 := by
  have h := w337652 w727006 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [v023688]

theorem w915336 : w168457 (1 : 𝓞 F) = 0 := by
  have h := w337652 w727006 (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [v023688]

theorem w200685 (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero => simp [w915336 w727006]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [w137327 w727006 (x ^ n) x]

theorem w102211 (n : ℤ) (x : 𝓞 F) : w168457 (n • x) ≤ v023688 n + w168457 x := by
  rw [zsmul_eq_mul, ← w337652 w727006 (F := F)]
  exact w137327 w727006 _ _

theorem w119883 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w168457 (g i) ≤ B) : w168457 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214858 w727006 (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := w608365 w727006 (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (w168457 (g a)) (w168457 (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem w687048 (w727006 : w291650) : w210387 := by
  intro d
  refine ⟨2 * (d : ℝ) * (w066321 d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := w554632 F d hd
  have hD : 1 ≤ w627752 F := w421693 w727006
  have hK : w168457 θ ≤ (w066321 d : ℝ) * w627752 F := hT.hθ
  have hΔ : v023688 Δ ≤ (w066321 d : ℝ) * w627752 F := hT.w870490
  have w892405 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have w647932 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := w249476 w727006 y w647932
  rw [hd, w337652 w727006] at h1
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      w168457 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ v023688 Δ + v023688 m + d * w168457 θ := by
    intro a _
    have r1 := w102211 w727006 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : v023688 (co x a % (Δ * m)) ≤ v023688 (Δ * m) := by
      apply w089074
      have hn := Int.emod_nonneg (co x a) w892405
      have hl := Int.emod_lt (co x a) w892405
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have w080042 := w291279 Δ m
    have w773159 := w200685 w727006 θ a
    have w126696 : (a : ℝ) * w168457 θ ≤ d * w168457 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (w779849 w727006 θ)
    linarith
  have hB : 0 ≤ v023688 Δ + v023688 m + d * w168457 θ := by
    have := w796135 Δ; have := w796135 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (w779849 w727006 θ)
    linarith
  have h2 := w119883 w727006 Finset.univ _ hB w220495
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have w110546 : ((d : ℝ) - 1) * v023688 Δ ≤ d * v023688 Δ := by nlinarith [w796135 Δ]
  have w041014 : (d : ℝ) * v023688 Δ ≤ d * ((w066321 d : ℝ) * w627752 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have w644369 : (d : ℝ) * w168457 θ ≤ d * ((w066321 d : ℝ) * w627752 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have w811978 : (d : ℝ) ≤ d * w627752 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end w439130.V.v801307.w962366
