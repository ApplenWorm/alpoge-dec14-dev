import P.M99962
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open L (w954675)
section w757402
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K]
variable [CharZero K]
end w757402
section w656313
variable {R : Type} [Ring R]
end w656313
section w497388
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w497388
section w024585
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K}
end w024585
section w342686
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w342686
section w873199
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K]
end w873199
section w067954
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w067954
section w161606
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w161606
section w708421
variable {R : Type} [Ring R]
end w708421
section w792039
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w792039
section w333880
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w333880
section w760348
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)
end w760348
theorem w983131 [w399838.T.Sc] (w768197 : w581521.w608183.T.w920562) (hU : w581521.w608183.T.w981869) (hE : w581521.w608183.T.w643235) (hG : w581521.w608183.T.w681509) : w581521.w608183.T.w024916 := by
  intro c
  obtain ⟨w929030, hCF⟩ := w768197 c
  obtain ⟨w685684, w768911⟩ := hU c
  obtain ⟨w110973, hCE⟩ := hE c
  obtain ⟨w661683, w868705⟩ := hG c
  refine ⟨2 * (w110973 + w661683 + w929030 + w685684 + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (w972854 l) _ d.ok.1
  have hU' := w768911 n L ℚ_[l] (w972854 l) _ d.ok.1
  have w745764 := hCE n L ℚ_[l] (w972854 l) _ d.ok.1
  have hg : w485211 L l β w661683 c := w868705 n L ℚ_[l] (w972854 l) _ d.ok.1
  intro k hk
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w591485 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := w052588 β
  have w055743 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have w982313 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos w308160 _
  obtain ⟨w370123, w919747, -, w087176, w681780⟩ := w965099 d hk
  obtain ⟨w009056, w578897, hki⟩ := w814451 w370123
  obtain ⟨w010802, w719053⟩ := w875976 w370123
  obtain ⟨⟨w119781, w503587⟩, w860707, w526752⟩ := w852756 w009056
  have hce := w343766 w919747
  have w958288 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have w368782 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have w514821 : v080436 (w972854 l) ((l : ℝ) ^ β) d.h := d.w236842.1 d.h (by simp)
  have w223575 : d.h ∈ LinearMap.range d.e.mulVecLin := (w472838 d).2 d.ty.1.mem.1
  have hz := d.ty.1.w084346.1
  have w045884 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 w982313)
  have hz2 : w873665 L c (k⁻¹.1 *ᵥ d.h) := w115481 (g := k⁻¹) w503587 hz
  have w596422 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (w472838 d).2 (by
    rw [mulVec_mulVec, w958288, ← mulVec_mulVec, d.ty.1.mem.1])
  have w058584 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have w980278 : v080436 (w972854 l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := w719053.v821038 w514821 (abs_nonneg _) w055743
    rw [w045884, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ w982313 (pow_le_pow_right₀ w937898 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have w718680 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left w055743 (inv_le_one_of_one_le₀ (one_le_pow₀ w937898))
  have w327800 : ((l : ℝ) ^ β) ^ w929030 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ w937898 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have w751357 : ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos w308160 _), one_mul]
    exact w327800.trans_lt (pow_lt_pow_right₀ w591485 (by have := d.ok.2; omega))
  have w993545 : ∀ i, w623087 (w972854 l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := w812166 w119781 (Submodule.mem_inf.1 hx).2; rwa [w058584] at this
      obtain ⟨y, hy, w336925, w446436⟩ := w419229 (inv_mem w087176) i _ hkx s hs (by simpa using w578897.v821038 hxs zero_le_one hs)
      refine ⟨y, hy, w336925, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at w446436; exact w446436
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(w472838 d).2 ?_, w812166 w503587 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, w958288, ← mulVec_mulVec, (w472838 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', w004599⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz w514821 (w785282 d) w223575 hr0 hrs w718680).1
    (w601765 d) hz2 w596422 w980278 w751357 w993545

  have w920765 : ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := w751357.le.trans hb1
  have w535795 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have w748506 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have w307693 : ((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left w055743 (by rw [mul_inv_le_iff₀ w982313, one_mul]; exact w327800)
  have w081848 : v080436 (w972854 l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using w514821 i
  have w079495 := (hU' _ d.h _ hz w514821 (w785282 d) w223575 w535795 w920765).2 u hu
  have w215240 := (hU' _ (-d.h) _ (w055779 hz) w081848 (w785282 d) (neg_mem w223575) w748506 w307693).2 u' hu'
  have w778901 := (hU' _ d.h _ hz w514821 (w785282 d) w223575 w535795 w920765).2 u⁻¹ w079495.2.2.1
  have w335678 := (hU' _ (-d.h) _ (w055779 hz) w081848 (w785282 d) (neg_mem w223575) w748506 w307693).2 u'⁻¹ w215240.2.2.1
  have huG : u ∈ G L ℚ_[l] := w745764.1 w079495.1
  have w913358 : u' ∈ G L ℚ_[l] := w745764.1 w215240.1
  have w839725 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem w009056 huG) w913358
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← w004599, w058584]
  have hwk : w * k = k * w := Units.ext (by simpa using w368782)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [w002159 d w745764.2.1 hu]; group
  have w694113 : k * u * (w * u') = k * u * u' * w := by rw [w002159 d w745764.2.1 hu']; group
  have w731111 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans w694113)
  have w335074 : ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := w385181 d (w685684 + w929030 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have w941249 : ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (w335074.trans (w804750 (l := l)).2)
  have w316566 : ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ w982313 (pow_le_pow_right₀ w937898 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have w208376 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [w045884]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := w456729 w079495.2.1 w316566
  have w826580 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := w215240.2.1; rw [hε2] at this; exact this
  have w215903 := w456729 w010802 w208376
  have hku : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using w545981 w578897 hu1 w215903 hε0 hε0
  have hg1 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using w545981 (w870892 hku w941249) w826580 hku hε0 hε0
  have hv1 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := w335678.2.1; rw [hε2] at this; exact this
  have w291978 := w456729 w778901.2.1 w316566
  have w677075 := w456729 w719053 w208376
  have hvu : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using w545981 (w870892 hv1 w941249) w291978 hv1 hε0 hε0
  have w317044 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using w545981 (w870892 hvu w941249) w677075 hvu hε0 hε0
  obtain ⟨m₁, hm₁, w903871⟩ := w255242 d w839725 hgh w731111 hε0 hg1 w317044 w335074
  have w933107 : ((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (w929030 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (w929030 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ w937898 (by
        calc C / 2 * β + β * (w929030 + 1) = (C / 2 + (w929030 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ w982313, le_inv_mul_iff₀ (pow_pos w308160 _)]; exact key
  have w371901 := w377393 w215240.2.2.1 w933107

  obtain ⟨w449538, -⟩ := w036934 d
  have w783857 := (w852756 w839725).2.1
  have w029414 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, w860707 _ d.cut.1]
  have w597725 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, w526752 _ d.cut.1]
  have w904687 := (w892238 d hu).2
  have w504623 := w892238 d hu'
  have w109029 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, w029414, mul_assoc k.1, w904687, mul_assoc, w504623.2]
  obtain ⟨k₂, w443083, w119697⟩ : ∃ k₂ : w872068 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, w053335 (Units.mul_inv k) (w860707 _ d.cut.1) d.cut.2.1, w053335 (Units.inv_mul k) (w526752 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have w259516 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, w903871, w443083]; exact w058652 (Units.inv_mul _) (w783857 _ d.cut.1) w109029)
  have w324254 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, w443083]
    exact w512798 ((w852756 w913358).2.1 _ d.cut.1) w029414 w504623.2 w504623.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [w259516, ← w324254, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have w431410 := (w497147 d (d.cut.1 d.x)).1
  have w756927 := (w359268 d).1
  have w460386 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left w431410.symm).eq.trans w756927
  have w537805 : ∀ κ : w427199 n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ w529410 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, w431410.eq, w756927]
    have w079641 : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, w529410, mul_assoc, w460386]
    have w736750 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, w079641, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [w736750]
  have w573381 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, w443083]; exact w537805 _ w029414
  have w731994 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, w119697]
    exact w537805 _ w597725
  have A1 := w498595 d (C := C) (by omega) w681780 w010802 w573381
  have A2 := w498595 d (C := C) (by omega) (κ := k⁻¹) (inv_mem w681780) w719053 w731994
  have w764194 : m₁ ∈ G L ℚ_[l] := (w814451 (Subgroup.mem_inf.1 hm₁).1).1
  have w210153 : k₂ ∈ G L ℚ_[l] := w259516 ▸ mul_mem (inv_mem w764194) w839725
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ from
      w774325 (mul_mem (mul_mem (inv_mem w449538) w210153) w449538) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     w044242 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, w874173⟩ := w079495.2.2.1
    rw [hs, w355587]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := w874173 q hq
    exact w084639 d (by omega) hg w745764.1 w745764.2.1 w745764.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, w371901, ?_⟩
  rw [hX]; exact mul_mem hA hB
end w581521.w608183
