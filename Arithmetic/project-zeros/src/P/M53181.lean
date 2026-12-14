module

public import P.M13880
public import P.M30507
public import P.M68424
public import P.M78216
public import P.M51484
public import P.M89128
public import P.M87359
public import P.M53512
public import P.M62570
public import P.M35487
public import P.M69938
public import P.M89410

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w364976

set_option maxHeartbeats 800000 in
theorem w420825 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (w380836 : 1 ≤ w402844)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ w231743.x)
    (hμ : (w379801.w386260 (L := L)).choose * w231743.w.w809109 * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + v384309 R.w120706 R.supp + w231743.a₀ * w231743.x ^ 5 * Real.sqrt w231743.I) /
          (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹) ^ 2 + 10 ≤ w231743.h)
    (w497236 : ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p ≤ w231743.a₀ * w231743.x ^ 2)
    (w823039 : ∑ p ∈ R.w937470, w231743.w.w866283 p = Real.log Q)
    (hem : ∑ ν : Fin w231743.N, w917169 (Real.log w231743.x) (R.S (.inl ν)) = ∑ b, w917169 (Real.log w231743.x) (w231743.w664428 b))
    (v : R.supp → Fin w231743.I → w541013.w556548 L)
    (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q')
    (w783857 : ∀ p ∈ R.w361913,
      ∑ b, (((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 (v p b)) + (R.L' p).v167553 (R.w147888 p.1 p.2 b)) -
          (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ≤
        (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)))
    (hgq : ∀ p ∈ R.w002556,
      ∑ ν : Fin w231743.N, (R.r' * w231743.a₀ * w917169 (Real.log w231743.x) (R.S (.inl ν)) -
          w231743.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) ≤
        (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w378991 X w698149)))
    (hcc : ∀ p ∈ R.w361913,
      (R.w120706 p.1).b (R.w654339 X ⊞₂ R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) ≤
          ∑ b, ((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 (v p b)) + w231743.w226739 p.1 * R.w141361 +
            (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ∧
        w231743.w226739 p.1 * R.w141361 - (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ≤
          (R.w120706 p.1).b (R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)))
    (w173639 : ∀ p ∈ R.w002556, w231743.w182585 * R.w141361 - w231743.w182585 * w231743.x ^ (-8 : ℝ) ≤
      (R.w120706 p.1).b (R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w378991 X w698149)))
    (w346592 : w530770 (R.w654339 X ⊞₂ R.w350316 X w698149) (R.w367924 X w698149) ≤ R.w141361 + w231743.I * w231743.x ^ (-9 : ℝ))
    (hm1 : (R.w654339 X).v463997 = 0) (w304552 : (R.w350316 X w698149).v463997 = 0) (w078760 : (R.w367924 X w698149).v463997 = 0)
    (w220255 : ∀ p : R.supp, (R.w131330 p.1 p.2 (v p) X w698149).v463997 = 0)
    (hn1 : w225675 (R.w654339 X ⊞₂ R.w350316 X w698149) ^ 2 ≤ w231743.I * w231743.x ^ 4)
    (w557215 : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) +
        ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) ≤ w231743.a₀ * w231743.x ^ 5 * Real.sqrt w231743.I)
    (yp w989778 y2 : w231743.w.W.M.F)
    (hyp : w231743.w.IsRat yp (R.Z ^ 20) (w231743.D + w231743.I * w231743.h))
    (w032931 : w225675 (w962033 yp) ≤ (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹)
    (w326064 : dist yp (R.w654339 X) ≤ w231743.x ^ (-11 : ℝ) * Real.sqrt (w231743.x * w231743.I) * Real.log w231743.x)
    (hyA : w231743.w.IsRat w989778 (R.Z ^ 20) (w231743.h / w231743.x))
    (w218463 : w225675 (w962033 w989778) ≤ (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹)
    (w450458 : dist w989778 (R.w350316 X w698149) ≤ (R.sc'.T)⁻¹)
    (hy2 : w231743.w.IsRat y2 (R.Z ^ 20) (w231743.h / w231743.x))
    (w338511 : w225675 (w962033 y2) ≤ (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹)
    (w135605 : dist y2 ((w231743.x ^ 10).toNNReal • R.w367924 X w698149) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) ≤
      w231743.D - R.r' * Real.log Q * w231743.a₀ * ∑ b, w917169 (Real.log w231743.x) (w231743.w664428 b) +
        Real.log Q / 2 * w231743.a₀ * (∑ ν : Fin w231743.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        w231743.I * w231743.a₀ / (3 * Real.sqrt w231743.x) := by
  classical
  obtain ⟨-, w046396⟩ := (w379801.w386260 (L := L)).choose_spec
  have w543909 : (5 : ℝ) ≤ Q := by exact_mod_cast R.w201351
  have w497336 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ w231743.x := le_trans (by nlinarith) hx
  have hx0 : 0 < w231743.x := by linarith
  have hI : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w081952 : 1 ≤ R.Z := le_trans (by norm_num) R.w472339
  have hh : 1 ≤ w231743.h := le_trans (one_le_pow₀ w081952) R.w723118
  have ha₀ : w231743.a₀ = w231743.h * w231743.x := rfl
  have hwt : ∀ p : v921748 L, 0 ≤ w231743.w.w866283 p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ v384309 R.w120706 R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.w120706 p).w017880
  have hT : w231743.x ^ 6 ≤ R.sc'.T := by
    have w713276 : R.w937470.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at w823039
      linarith
    obtain ⟨p, hp⟩ := w713276
    have w112801 := (R.w487660 p (Finset.mem_filter.1 hp).1).2.1
    have w931850 : w231743.x ^ 6 ≤ R.Z := by
      have h1 : w231743.x ^ (6 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.w128842])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
      have h4 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.w357577]
    calc w231743.x ^ 6 ≤ R.Z := w931850
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ w402844 := pow_le_pow_right₀ w081952 w380836
      _ ≤ R.sc'.T := w112801
  have w926587 : 0 ≤ w231743.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ w231743.h := by linarith
  have w556402 : 0 ≤ (w231743.I : ℝ) * w231743.h := mul_nonneg (by linarith) h0
  set Θ := v384309 R.w120706 R.supp with w064149
  set W := w231743.a₀ * w231743.x ^ 5 * Real.sqrt w231743.I with w591657
  set δ₀ := (w231743.x * (1 + Θ))⁻¹ with w930953
  have w650868 : 0 < 1 + Θ := by linarith
  have w522544 : 0 < δ₀ := inv_pos.2 (mul_pos hx0 w650868)
  have w547309 : 0 ≤ W := mul_nonneg (mul_nonneg w926587 (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.w097980
  have hD := R.w291785
  have w721523 : v384309 R.w120706 (R.w047426 ∪ R.w937470) = Θ := by rw [hU]
  have w739633 : 20 * δ₀ * (1 + v384309 R.w120706 (R.w047426 ∪ R.w937470)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = w231743.x⁻¹ := by
      rw [w930953, mul_inv, mul_assoc, inv_mul_cancel₀ w650868.ne', mul_one]
    rw [w721523, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have w565316 : R.w378991 X w698149 = w231743.w182585.toNNReal • R.w367924 X w698149 := rfl
  have w622256 : (R.w378991 X w698149).v463997 = 0 := by rw [w565316, w357961.w560912.w064075, w078760, mul_zero]
  have w355856 : ∀ p ∈ R.w361913, dist ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) v887503.o =
      w225675 (R.w131330 p.1 p.2 (v p) X w698149) := by
    intro p _
    have h0 := (R.w120706 p.1).v485645.w128974 (R.w131330 p.1 p.2 (v p) X w698149)
    rw [w883580.w738729 (w220255 p)] at h0
    exact h0
  have w049608 : ∀ p : v921748 L, dist ((R.w120706 p).v885041 (R.w378991 X w698149)) v887503.o = w225675 (R.w378991 X w698149) := by
    intro p
    have h0 := (R.w120706 p).v485645.w128974 (R.w378991 X w698149)
    rw [w883580.w738729 w622256] at h0
    exact h0
  have w520554 : ∑ p ∈ R.w047426 ∪ R.w937470, w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o ≤ W := by
    have e1 : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * dist ((R.w641512 v X w698149).n p.1) v887503.o =
        ∑ p ∈ R.w047426, w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o :=
      R.w391366 (fun p => w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o)
    have e2 : ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * dist ((R.w641512 v X w698149).n p.1) v887503.o =
        ∑ p ∈ R.w937470, w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o :=
      R.w755381 (fun p => w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o)
    have w694113 : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * dist ((R.w641512 v X w698149).n p.1) v887503.o =
        ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.w641512 v X w698149).n p.1 = (R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149) from
          R.w550730 v X w698149 p (R.w711524 hp), w355856 p hp]
    have w033666 : ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * dist ((R.w641512 v X w698149).n p.1) v887503.o =
        ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.w641512 v X w698149).n p.1 = (R.w120706 p.1).v885041 (R.w378991 X w698149) from
          R.w306748 v X w698149 p (R.w413456 hp), w049608 p.1]
    calc ∑ p ∈ R.w047426 ∪ R.w937470, w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o
        = ∑ p ∈ R.w047426, w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o +
          ∑ p ∈ R.w937470, w231743.w.w866283 p * dist ((R.w641512 v X w698149).n p) v887503.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans w694113) (e2.symm.trans w033666)
      _ ≤ W := w557215
  obtain ⟨p₁, p₂, -, hp₂, w999239, w780940, ha, hb, hc⟩ := w046396 w231743.w.tov166225 w231743.w.w809109 w231743.w.m0 w231743.w.w949725 R.cp R.w120706
    (R.w641512 v X w698149) (R.w195274 v X w698149) R.w047426 R.w937470 hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.w890586 v X w698149 hp) (fun p hp => R.w408896 v X w698149 hp)
    yp w989778 y2 (R.Z ^ 20) (w231743.D + w231743.I * w231743.h) (w231743.h / w231743.x) (w231743.h / w231743.x) δ₀ W
    (one_le_pow₀ w081952) hyp hyA hy2 w032931 w218463 w338511 w522544 w739633 w547309 w520554
  rw [w721523] at w999239 w780940 ha hc
  set μ := (w379801.w386260 (L := L)).choose * w231743.w.w809109 * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with w795119
  set n := (R.w641512 v X w698149).n with hn
  have w895817 : ∑ p ∈ R.w047426, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
        (R.w120706 p).b p₁ (n p)) +
      ∑ p ∈ R.w937470, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
        ((R.w120706 p).b p₂ (n p) - (R.w120706 p).b y2 (n p))) ≤
      w231743.D + w231743.I * w231743.h + w231743.h / w231743.x + w231743.h / w231743.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.w047426, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
          (R.w120706 p).b p₁ (n p)) =
        ∑ p ∈ R.w047426, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p)) -
          ∑ p ∈ R.w047426, w231743.w.w866283 p * (R.w120706 p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.w937470, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
          ((R.w120706 p).b p₂ (n p) - (R.w120706 p).b y2 (n p))) =
        ∑ p ∈ R.w937470, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p)) -
          ∑ p ∈ R.w937470, w231743.w.w866283 p * (R.w120706 p).b p₂ (n p) +
          ∑ p ∈ R.w937470, w231743.w.w866283 p * (R.w120706 p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have w076856 : 0 ≤ 2 * dist yp (R.w654339 X) + 2 * dist w989778 (R.w350316 X w698149) + dist p₁ (yp ⊞₂ w989778) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((w231743.x ^ 10).toNNReal • R.w367924 X w698149) := by positivity
  set E := 2 * dist yp (R.w654339 X) + 2 * dist w989778 (R.w350316 X w698149) + dist p₁ (yp ⊞₂ w989778) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((w231743.x ^ 10).toNNReal • R.w367924 X w698149) with w730890
  have w201494 : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) -
        3 * (w231743.I + 1) * w231743.x ^ (-8 : ℝ) * ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p -
        E * ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) ≤
      ∑ p ∈ R.w047426, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
        (R.w120706 p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w231743.w226739 p.1 = ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p :=
      R.w391366 (fun p => w231743.w.w866283 p * w231743.w226739 p)
    have eT : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * ((R.w120706 p.1).b yp (n p.1) + (R.w120706 p.1).b w989778 (n p.1) -
          (R.w120706 p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.w047426, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
          (R.w120706 p).b p₁ (n p)) :=
      R.w391366 (fun p => w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) - (R.w120706 p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.w361913, (w231743.w.w866283 p.1 * ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) -
          3 * (w231743.I + 1) * w231743.x ^ (-8 : ℝ) * (w231743.w.w866283 p.1 * w231743.w226739 p.1) -
          E * (w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149))) =
        ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) -
          3 * (w231743.I + 1) * w231743.x ^ (-8 : ℝ) * ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p -
          E * ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.w361913, (w231743.w.w866283 p.1 * ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) -
          3 * (w231743.I + 1) * w231743.x ^ (-8 : ℝ) * (w231743.w.w866283 p.1 * w231743.w226739 p.1) -
          E * (w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149))) ≤
        ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * ((R.w120706 p.1).b yp (n p.1) + (R.w120706 p.1).b w989778 (n p.1) -
          (R.w120706 p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149) := R.w550730 v X w698149 p (R.w711524 hp)
    rw [hnp]
    have hvol : (R.w120706 p.1).w907786 ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) = 0 :=
      ((R.w120706 p.1).v485645.w453492 _ (R.w378991 X w698149)).2.1
    have hpc := w872282.w232740 (R.w120706 p.1) (yp := yp) (yh := R.w654339 X) (w989778 := w989778) (fa := R.w350316 X w698149)
      (p₁ := p₁) hvol
    rw [w355856 p hp] at hpc
    obtain ⟨hc1, w009678⟩ := hcc p hp
    have hg := w783857 p hp
    rw [Finset.sum_add_distrib] at hg
    have w143865 := w603083 (R.w131330 p.1 p.2 (v p) X w698149)
    have w426862 : (2 * dist yp (R.w654339 X) + 2 * dist w989778 (R.w350316 X w698149) + dist p₁ (yp ⊞₂ w989778)) *
        w225675 (R.w131330 p.1 p.2 (v p) X w698149) ≤ E * w225675 (R.w131330 p.1 p.2 (v p) X w698149) := by
      refine mul_le_mul_of_nonneg_right ?_ w143865
      rw [w730890]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (w231743.x ^ 10).toNNReal • R.w367924 X w698149)]
    have inner : ∑ b, (R.L' p).v167553 (R.w147888 p.1 p.2 b) - 3 * (w231743.I + 1) * w231743.x ^ (-8 : ℝ) * w231743.w226739 p.1 -
        E * w225675 (R.w131330 p.1 p.2 (v p) X w698149) ≤
        (R.w120706 p.1).b yp ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) +
          (R.w120706 p.1).b w989778 ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) -
          (R.w120706 p.1).b p₁ ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) := by
      linarith only [hg, hc1, w009678, hpc, w426862]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin w231743.N, (R.r' * w231743.a₀ * w917169 (Real.log w231743.x) (R.S (.inl ν)) -
      w231743.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with w281082
  set w673289 := w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) + w231743.w182585 * w231743.x ^ (-8 : ℝ) + w231743.w182585 * (w231743.I * w231743.x ^ (-9 : ℝ)) +
      w231743.w182585 * (w231743.I * w231743.x ^ 4 * (w231743.x ^ 10)⁻¹ / 2) with w262948
  have w505035 : 0 ≤ w231743.w182585 := mul_nonneg (by positivity) w926587
  have ht : ((w231743.w182585.toNNReal : ℝ≥0) : ℝ) = w231743.w182585 := Real.coe_toNNReal _ w505035
  have w709511 : 0 < w231743.x ^ 10 := pow_pos hx0 10
  have w770969 : (((w231743.x ^ 10).toNNReal : ℝ≥0) : ℝ) = w231743.x ^ 10 := Real.coe_toNNReal _ w709511.le
  have hρ : 0 < (w231743.x ^ 10).toNNReal := Real.toNNReal_pos.2 w709511
  have hnq : w225675 (R.w654339 X ⊞₂ R.w350316 X w698149) ^ 2 / (2 * w231743.x ^ 10) ≤ w231743.I * w231743.x ^ 4 * (w231743.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ w231743.I * w231743.x ^ 4 / (2 * w231743.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : w231743.w182585 * (w530770 (R.w654339 X ⊞₂ R.w350316 X w698149) (R.w367924 X w698149) + w225675 (R.w654339 X ⊞₂ R.w350316 X w698149) ^ 2 / (2 * w231743.x ^ 10)) ≤
      w231743.w182585 * (R.w141361 + w231743.I * w231743.x ^ (-9 : ℝ) + w231743.I * w231743.x ^ 4 * (w231743.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [w346592, hnq]) w505035
  have w293824 : w225675 (R.w378991 X w698149) = w231743.w182585 * w225675 (R.w367924 X w698149) := by rw [w565316, w889675, ht]
  have w190232 : Real.log Q * (G - w673289) - E * ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) ≤
      ∑ p ∈ R.w937470, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
        ((R.w120706 p).b p₂ (n p) - (R.w120706 p).b y2 (n p))) := by
    have w638097 : ∑ p ∈ R.w002556, w231743.w.w866283 p.1 = Real.log Q := (R.w755381 fun p => w231743.w.w866283 p).trans w823039
    have eT : ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * ((R.w120706 p.1).b yp (n p.1) + (R.w120706 p.1).b w989778 (n p.1) -
          ((R.w120706 p.1).b p₂ (n p.1) - (R.w120706 p.1).b y2 (n p.1))) =
        ∑ p ∈ R.w937470, w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
          ((R.w120706 p).b p₂ (n p) - (R.w120706 p).b y2 (n p))) :=
      R.w755381 (fun p => w231743.w.w866283 p * ((R.w120706 p).b yp (n p) + (R.w120706 p).b w989778 (n p) -
        ((R.w120706 p).b p₂ (n p) - (R.w120706 p).b y2 (n p))))
    have s1 : ∑ p ∈ R.w002556, (w231743.w.w866283 p.1 * (G - w673289) - E * (w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149))) =
        Real.log Q * (G - w673289) - E * ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) := by
      rw [← w638097]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.w002556, (w231743.w.w866283 p.1 * (G - w673289) - E * (w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149))) ≤
        ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * ((R.w120706 p.1).b yp (n p.1) + (R.w120706 p.1).b w989778 (n p.1) -
          ((R.w120706 p.1).b p₂ (n p.1) - (R.w120706 p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.w120706 p.1).v885041 (R.w378991 X w698149) := R.w306748 v X w698149 p (R.w413456 hp)
    rw [hnp, w293824]
    have hg := hgq p hp
    have hc := w173639 p hp
    have hpq := w872282.w001140 (R.w120706 p.1) (yp := yp) (yh := R.w654339 X) (w989778 := w989778) (fa := R.w350316 X w698149)
      (F := R.w367924 X w698149) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) w231743.w182585.toNNReal (w231743.x ^ 10).toNNReal hρ hm1 w304552 w078760 hp₂
    rw [← w730890, ht, w770969, ← w565316] at hpq
    have inner : G - w673289 - E * (w231743.w182585 * w225675 (R.w367924 X w698149)) ≤
        (R.w120706 p.1).b yp ((R.w120706 p.1).v885041 (R.w378991 X w698149)) + (R.w120706 p.1).b w989778 ((R.w120706 p.1).v885041 (R.w378991 X w698149)) -
          ((R.w120706 p.1).b p₂ ((R.w120706 p.1).v885041 (R.w378991 X w698149)) - (R.w120706 p.1).b y2 ((R.w120706 p.1).v885041 (R.w378991 X w698149))) := by
      linarith only [hg, hc, hpq, hip, w262948]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have w418287 : w231743.x ^ (-8 : ℝ) = (w231743.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w251914 : w231743.x ^ (-9 : ℝ) = (w231743.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w420780 : w231743.x ^ (-11 : ℝ) = (w231743.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w801992 := w274936.w541538 hx1 (show 1 ≤ 8 by norm_num)
  have w846191 := w274936.w541538 hx1 (show 3 ≤ 8 by norm_num)
  have w941135 := w274936.w541538 hx1 (show 3 ≤ 9 by norm_num)
  have w861128 := w274936.w541538 hx1 (show 7 ≤ 10 by norm_num)
  have w195566 := w274936.w541538 hx1 (show 8 ≤ 11 by norm_num)
  have w052748 : w231743.h ≤ w231743.I * w231743.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have w271662 : 3 * (w231743.I + 1) * w231743.x ^ (-8 : ℝ) * ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p ≤
      6 * w231743.I * w231743.h := by
    rw [w418287]
    have hA : ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p ≤ w231743.h * w231743.x ^ 3 := by
      rw [ha₀] at w497236; linarith only [w497236]
    have w376869 : 0 ≤ (w231743.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (w231743.x ^ 8)⁻¹ * ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p ≤ w231743.h := by
      linarith only [mul_le_mul_of_nonneg_left hA w376869, mul_le_mul_of_nonneg_left w846191 h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (w231743.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have w067427 : w673289 ≤ 6 * w231743.I * w231743.h := by
    rw [w262948, w418287, w251914]
    unfold w177254.w182585
    rw [ha₀]
    linarith only [w052748, mul_le_mul_of_nonneg_left w801992 w556402, mul_le_mul_of_nonneg_left w846191 h0,
      mul_le_mul_of_nonneg_left w941135 w556402, mul_le_mul_of_nonneg_left w861128 w556402]
  have w939158 : Real.sqrt w231743.I * Real.sqrt w231743.I = w231743.I := Real.mul_self_sqrt (by linarith)
  have w339423 : Real.sqrt w231743.I ≤ w231743.I := by
    have : 1 ≤ Real.sqrt w231743.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, w939158]
  have w356638 : Real.sqrt w231743.x ≤ w231743.x := by
    have : 1 ≤ Real.sqrt w231743.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have w246520 : Real.log w231743.x ≤ w231743.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have w232948 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have w739562 : 0 ≤ (w231743.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have w110546 : dist yp (R.w654339 X) * W ≤ w231743.I * w231743.h := by
    have e : dist yp (R.w654339 X) ≤ (w231743.x ^ 11)⁻¹ * (w231743.x * Real.sqrt w231743.I) * w231743.x := by
      refine w326064.trans ?_
      rw [w420780, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w356638 (Real.sqrt_nonneg _)) w739562)
        w246520 w232948 (mul_nonneg w739562 (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.w654339 X) * W ≤ (w231743.x ^ 11)⁻¹ * (w231743.x * Real.sqrt w231743.I) * w231743.x * W :=
          mul_le_mul_of_nonneg_right e w547309
      _ = w231743.h * (Real.sqrt w231743.I * Real.sqrt w231743.I) * (w231743.x ^ 8 * (w231743.x ^ 11)⁻¹) := by rw [w591657, ha₀]; ring
      _ ≤ w231743.h * w231743.I * 1 := by rw [w939158]; exact mul_le_mul_of_nonneg_left w195566 (mul_nonneg h0 (by linarith only [hI]))
      _ = w231743.I * w231743.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (w231743.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have w252423 : (dist w989778 (R.w350316 X w698149) + dist y2 ((w231743.x ^ 10).toNNReal • R.w367924 X w698149)) * W ≤ 2 * (w231743.I * w231743.h) := by
    calc _ ≤ (2 * (w231743.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [w450458, w135605, hTi]) w547309
      _ = 2 * w231743.h * Real.sqrt w231743.I * (w231743.x ^ 6 * (w231743.x ^ 6)⁻¹) := by rw [w591657, ha₀]; ring
      _ = 2 * w231743.h * Real.sqrt w231743.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (w231743.I * w231743.h) := by linarith only [mul_le_mul_of_nonneg_left w339423 h0]
  have w477740 : (dist p₁ (yp ⊞₂ w989778) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (w231743.I * w231743.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [w650868, w547309])]
      linarith only [mul_nonneg w522544.le w650868.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [w930953]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [w999239, w780940]) w547309
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (w231743.I * w231743.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ w231743.I)]
  have w726914 : E * ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) +
      E * ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) ≤ 22 * w231743.I * w231743.h := by
    have w565702 := mul_le_mul_of_nonneg_left w557215 w076856
    have w779616 : E * W = 2 * (dist yp (R.w654339 X) * W) +
        2 * ((dist w989778 (R.w350316 X w698149) + dist y2 ((w231743.x ^ 10).toNNReal • R.w367924 X w698149)) * W) +
        (dist p₁ (yp ⊞₂ w989778) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [w730890]; ring
    linarith only [w565702, w779616, w110546, w252423, w477740]
  have hG : G = R.r' * w231743.a₀ * ∑ b, w917169 (Real.log w231743.x) (w231743.w664428 b) -
      w231743.a₀ / 2 * ∑ ν : Fin w231743.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [w281082, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := w274936.v524025 hh hI w497336.le hx ha₀ hμ w895817 w201494 w190232 w271662 w067427 w726914
  rw [hG] at hfin
  linarith only [hfin]

end w364976

end w920300
