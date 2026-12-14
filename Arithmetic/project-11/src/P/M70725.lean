import P.M93981
import P.M92309
import P.M23309

open scoped BigOperators

noncomputable section

namespace w403962

open w357961 w357961.w560388.w846893 MvPolynomial NumberField

private theorem w744802 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have w958299 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) w958299,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem w098683 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have w227239 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have w093538 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have w826431 : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left w826431 h0, mul_le_mul_of_nonneg_left w093538 h0, mul_nonneg h0 hS0]

theorem w123011 (d r s l m κ : ℕ) (τ : w439130.v896959.v574918 r → ℝ) {J : ℝ} (w513829 : 0 < J)
    (j : ℕ) : w439130.v896959.w868153 d r s l m κ (fun x => τ x / J) j = w439130.v896959.w868153 d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [w439130.v896959.w868153]; ring
  | succ j => simp only [w439130.v896959.w868153, max_div_div_right w513829.le]; ring

theorem w091853 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : w439130.v896959.v574918 r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ w439130.v896959.w868153 d r s l m κ τ j := by
  have := hτ w439130.v896959.v574918.v604374
  have := hτ w439130.v896959.v574918.w277002
  have := hτ w439130.v896959.v574918.v599770
  have := hτ w439130.v896959.v574918.v641011
  have := hτ w439130.v896959.v574918.c
  have := hτ w439130.v896959.v574918.m
  have : 0 ≤ max (τ w439130.v896959.v574918.a) (max (τ w439130.v896959.v574918.b) (τ w439130.v896959.v574918.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [w439130.v896959.w868153] <;> positivity

theorem w038514 (d t : ℕ) : 8 * d ≤ w439130.v896959.w807948 d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [w439130.v896959.w807948, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem w377513 (s d t : ℕ) :
    2 * s + 1 ≤ w439130.v896959.w900349 s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [w439130.v896959.w900349, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem w928720 {s m κ d t : ℕ} {h o : ℝ}
    {z : w439130.v896959.v574918 (w439130.v896959.w807948 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : w439130.v896959.w406886 d (w439130.v896959.w807948 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : w439130.v896959.w807948 d t * o ≤ h) (j : ℕ) :
    w439130.v896959.w868153 d (w439130.v896959.w807948 d t) s (w439130.v896959.w900349 s d t) m κ (fun x => w439130.v896959.w168457 (z x)) j +
        h ≤
      w439130.v896959.v387176 d s (w439130.v896959.w900349 s d t) m κ j *
        w439130.v023688 (Algebra.norm ℤ (z (w439130.v896959.w031609 (w439130.v896959.w807948 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have w485201 : (w439130.v896959.w807948 d t : ℝ) = 22 * w := by rw [hw, w439130.v896959.w807948]; push_cast; ring
    have el : (w439130.v896959.w900349 s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, w439130.v896959.w900349]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have w529526 : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← w485201]
    have hy0 : 0 ≤ y := ho.trans w529526
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have w766643 : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.w641148 w439130.v896959.v574918.v604374 (by simp)
    have h2 := fd.w641148 w439130.v896959.v574918.w277002 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [w485201, ← hy] at h3 h4
    have w727708 : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [w485201, w727708] at h5
    have hT : (1 : ℝ) ≤ w439130.v896959.w355979 m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold w439130.v896959.w355979; positivity))
    have := w744802 (S := w439130.v896959.w168457 (z .v604374) + w439130.v896959.w168457 (z .w277002))
      (a := w439130.v896959.w168457 (z .v599770) + w439130.v896959.w168457 (z .v641011))
      (N := w439130.v023688 (Algebra.norm ℤ (z .v034202))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have w382967 : ((w439130.v896959.w355979 m * (w439130.v896959.w900349 s d t - (2 * s + 1)) : ℕ) : ℝ) =
        w439130.v896959.w355979 m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (w377513 s d t), el]
      push_cast
      ring
    dsimp only [w439130.v896959.w868153, w439130.v896959.v387176, w439130.v896959.w031609]
    rw [w382967, w485201, el]
    linarith
  | succ j =>
    have h1 := fd.w641148 w439130.v896959.v574918.a (by simp)
    have h2 := fd.w641148 w439130.v896959.v574918.b (by simp)
    have h3 := fd.w641148 w439130.v896959.v574918.c (by simp)
    have h4 : (8 * d : ℝ) ≤ w439130.v896959.w807948 d t := by exact_mod_cast w038514 d t
    dsimp only [w439130.v896959.w868153, w439130.v896959.v387176, w439130.v896959.w031609]
    rw [Finset.sum_range_succ]
    exact w098683 hd' κ.cast_nonneg (by exact_mod_cast w146035 hd κ j)
      (by exact_mod_cast w652662 hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.w597550

end w403962
