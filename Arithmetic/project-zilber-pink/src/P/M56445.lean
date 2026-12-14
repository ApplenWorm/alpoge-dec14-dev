module

public import P.M81181
public import P.M40626
public import P.M49124

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (IsRat w953472 w705811 w580555 w028810 w889539)
export _root_.w357961.w080701 (w280452 w508889 w396236 w586893)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.IsRat
export _root_.w357961.w080701.IsRat (v189190)
end w357961.w534253.w357961.w080701.IsRat
namespace w357961.w534253.w357961.w080701.v155653
export _root_.w357961.w080701.v155653 (w054780)
end w357961.w534253.w357961.w080701.v155653
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.v155653
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.v155653
open w903466 w936444

variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}

structure v493898 (d : v622112 A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.w456816 16
  high : (r : ℝ) * s.w456816 16 ≤ R + 3 * s.lam * s.t + s.w109547 16
  fin : A.w152852 z₀
  w484530 : w322661 z₀ (s.w456816 16) (r * s.w456816 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.v463997| ≤ 2 * s.w109547 16
  w305471 : dist z₀ (y ⊞₂ w999028 s.v066965 s.lam • G) ≤ 3 * s.w109547 16
  red : w953472 (s.w109547 16) fun p : w353565 C₀ s.J =>
    dist (A.w420401 p.1 z₀) (A.w420401 p.1 y ⊞₂ w999028 s.v066965 s.lam • A.w420401 p.1 G) ≤ 3 * s.w109547 16

theorem IsRat.w046131 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : w919496.val (⊤ : A.M.Sub Unit) = 1 := w280452 A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), w694147.val_bot] at h₁
  exact zero_ne_one h₁

theorem w907836 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in v620471, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, v493898 d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := w508889 hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', w580555, w028810 4, w194841 4, w705811, w687751 1 (c + 2)]
    with s w046396 hp ht hl hti w513829
  intro y G R D hy hG hR hD
  have hN := w521046 (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have w857782 : s.w109547 16 ≤ 1 := by simpa [Sc.w109547] using hti.2.2.2 (Nat.zero_le 16)
  have w221876 := IsRat.w046131 hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have w462571 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : w999028 s.v066965 s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : w999028 s.v066965 s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have w846345 := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, w892596⟩ := w046396 y _ R _ D _ hy (hG.smul hA _) (hR.trans (w462571 (by omega)))
    (e₁.trans (w462571 (by omega))) (hD.trans w846345) ((e₂.trans (by simpa using w513829)).trans w846345)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.w109547 16 := div_nonneg (by nlinarith) hT.le
  have w974735 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at w974735
  have w800715 := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.w109547 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.w109547 16⌉₊ = r at w974735 w800715
  obtain ⟨z₀, hfin, w113729, hDz, w441784, w850081⟩ := IsRat.v189190 hA hu hT (R' := r * s.w109547 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have w125360 := w314219 (s := s) (by linarith) 16
  have w306891 := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [w125360], by rw [w125360]; exact w974735.le, hfin, by rwa [w125360], ?_, w850081,
    (dist_triangle _ u _).trans (by linarith), w892596.mono w306891 fun p hq => ?_⟩
  · nlinarith [w462571 (show c + 2 ≤ c + C' + 2 by omega), w462571 (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.w420401 p.1 (w999028 s.v066965 s.lam • G) = w999028 s.v066965 s.lam • A.w420401 p.1 G from
      w560912.w903514 ..] at hq
    linarith [w586893 p.1 z₀ u, dist_triangle (A.w420401 p.1 z₀) (A.w420401 p.1 u)
      (A.w420401 p.1 y ⊞₂ w999028 s.v066965 s.lam • A.w420401 p.1 G)]

theorem w823862 (hA : w339979 d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.w253057 C₀ + 1) → w328301) (σ : Fin (2 * r) → Fin (s.w253057 C₀ + 1)), A.w152852 z₀ →
    w322661 z₀ (s.w456816 16) (r * s.w456816 16) → (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (w748927 ℚ ∘ σ) →
    A.w152852 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    w953472 (s.w109547 21) fun p : w353565 C₀ s.J => Function.Injective (w748927 (w637941 p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : w637941 p.1) ≠ w748927 _ (σ v)) →
      dist (A.w420401 p.1 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i => g i • z₀) σ x))
        (w784210 (A.res p.1).mass (w748927 _) (s.w456816 16) r (fun i => g i • A.w420401 p.1 z₀) σ x) ≤
          s.w109547 21 := by
  filter_upwards [w180059 h₀, w396236 hA h₀ 21, w580555, w194841 (4 * C), w705811,
    w687751 1 16] with s hs w423081 hp w885339 hti w513829
  intro r z₀ g σ fin w484530 hr hD hinj
  obtain ⟨w748506, w463900, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have w125360 := w314219 hl.le 16
  have hT : s.w109547 16 * s.lam ^ 16 = 1 := by simpa [Sc.w109547] using w625936 hl 0 16
  have w404670 := (hti.2.2.1 16).le
  have w857782 : s.w109547 16 ≤ 1 := by simpa [Sc.w109547] using hti.2.2.2 (Nat.zero_le 16)
  have w370961 : 0 < s.w456816 16 := by rw [← NNReal.coe_pos, w125360]; exact hti.2.2.1 16
  obtain ⟨hfin, w785565⟩ := w321313 g hA w370961 fin w484530 hinj
  refine ⟨hfin, w785565.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.w253057 C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left w463900 (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [w125360]
    nlinarith [mul_le_mul_of_nonneg_left h₁ w404670, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (w885339.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := w321064 g (σ := σ) hA w370961 fin w484530
  obtain ⟨E, hE, hH, w101753⟩ := w049009 hinj hU
  have w181890 : E.w492462 = 2 * r := by simp [w904492.v999155.w492462, hE, w609962]
  refine (w423081 E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [w181890]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [w181890, hH]; push_cast; exact w463900.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.w456816 16 : ℝ) = 1 by rw [w125360, mul_comm, hT],
        one_mul]; simp only [hE, w609962]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ w513829) (sq_nonneg s.J)]
  · exact (w940015 g p.1 hinj h' hE w101753 hq x hx).trans
      (by rw [w125360]; exact mul_le_of_le_one_left (hti.2.2.1 21).le w857782)

theorem w627883 {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : w058570 K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → w328301) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := w784210 W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      w225675 z₀ ^ 2 - w225675 (ξ 0) ^ 2 + 2 * (w225675 (ξ 0) ^ 2 - 𝔼 i, w530770 (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      w225675 z₀ ^ 2 + w225675 (ξ 0) ^ 2 - 2 * w530770 (g i • z₀) (ξ (ν i)) := fun i => by
    rw [w530770, w889539 W.mass σ (ν i) 0, show w225675 (g i • z₀) = w225675 z₀ by
      rw [w225675, w225675, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, w834850]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem w245455 (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → w328301} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (w005195 : w637941 P → (A.res P).M.F) (c : Fin k → w637941 P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : w637941 P) ≠ c v) → dist (A.w420401 P (ξ x)) (w005195 x) ≤ δ) :
    dist (g P • A.w420401 P z₀) (A.w420401 P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (w748927 ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := w054780 (K := w637941 P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (w748927 ℚ j))
  have hx : w748927 (w637941 P) i' = w748927 (w637941 P) i := by
    simp only [w748927]; push_cast [hi']; rw [CharP.cast_eq_zero (w637941 P) (P : ℕ)]; ring
  have e₁ : dist (A.w420401 P (ξ (w748927 ℚ i))) (w005195 (w748927 _ i)) ≤ δ := h _ hi
  have e₂ : dist (w005195 (w748927 _ i)) (A.w420401 P (ξ (w748927 ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, w748927 (w637941 P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← w484024, ← w484024]
  linarith [dist_triangle4 (A.w420401 P (g (i + 1) • z₀)) (A.w420401 P (ξ (w748927 ℚ i)))
    (A.w420401 P (ξ (w748927 ℚ i'))) (A.w420401 P (g (i' + 1) • z₀)),
    dist_triangle (A.w420401 P (ξ (w748927 ℚ i))) (w005195 (w748927 _ i)) (A.w420401 P (ξ (w748927 ℚ i'))),
    w586893 P (g (i + 1) • z₀) (ξ (w748927 ℚ i)),
    w586893 P (ξ (w748927 ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (w748927 ℚ i')) (g (i' + 1) • z₀)]

end w357961.w534253.w357961.w080701.v155653
