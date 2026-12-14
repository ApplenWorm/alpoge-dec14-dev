module
public import P.M66912
public import P.M25666
public import P.M73365
public import P.M78346
public import P.M33637
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem w322107 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have w960908 : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, w960908]
  rw [w960908]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem v982414 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem w122604 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using v982414 ν m
  · simpa [ν.map_neg] using v982414 ν m

private theorem w663002 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem w433172 {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : w012249 p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have w745958 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one w745958
  have hle : w012249 p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have w626662 : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => w626662 _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ w012249 p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, w745958, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (w626662 _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem w835629 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (x : F) :
    w698702 w (algebraMap F L x) = w191320 (F := F) w * w698702 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold w698702 w191320
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem w749436
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w541714 : w323510) (w410659 : w210971)
    (w146387 : w670075) (w403273 : w356851) (w376242 : w205310)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0) (w573381 : 0 < -w698702 v (w420111 W) ∧ -w698702 v (w420111 W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * w698702 w (w267276 P.e 0 a - w267276 P.e 0 b) =
        (p - 1) * w698702 w (algebraMap F L (w420111 W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < w191320 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : w432164 w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := w807798 h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have w601570 : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have w596092 : w698702 w (6 * p : L) = 0 := by
    have h := w835629 hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, w626395, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have w258551 : ν' (6 * p : L) = 0 := by
    rw [w601570, hν _ (mul_ne_zero (by norm_num) hpL), w596092]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine w663002 ν' (by exact_mod_cast v982414 ν' 2)
      (by exact_mod_cast v982414 ν' (3 * p)) ?_
    rw [← w258551]
    congr 1
    push_cast
    ring
  have w710571 : ν' (p : L) = 0 := by
    refine w663002 ν' (v982414 ν' p) (by exact_mod_cast v982414 ν' 6) ?_
    rw [← w258551]
    congr 1
    ring
  have w114016 : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, w258551, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := w433172 (ι := ι) hζ ν'
  set w679713 : ℂ := ZMod.stdAddChar (1 : ZMod p) with w745958
  have w058540 : w679713 ∈ w012249 p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : w012249 p := ⟨w679713, w058540⟩ with hz₁
  set η : L := κ z₁ with hη
  have w953380 : ι η = w679713 := hκ z₁
  have w204002 : w679713 ^ p = 1 := by
    rw [w745958, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have w103887 : w679713 ≠ 1 := by
    rw [w745958, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have w799375 : η ^ p = 1 := ι.injective (by rw [map_pow, w953380, w204002, map_one])
  have w387727 : 1 - η ≠ 0 := fun h => w103887 (by rw [← w953380, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [w799375, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left w387727
  have w690780 : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have w073256 : 0 ≤ ν' η := hκν z₁
  have w089901 : ν' (1 - η) = 0 := by
    refine w663002 ν' (le_trans (le_min (by simp) w073256) (ν'.map_sub _ _))
      ?_ (by rw [w690780, w710571])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg w073256 j
  obtain ⟨c, hc0, hcd, hL⟩ := w541714 p (by omega)
  have w856366 : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine w663002 ν' (w122604 ν' c) (w122604 ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact w114016
  set t : ℝ := (w191320 (F := F) w : ℝ) * ((-w698702 v (w420111 W) : ℤ) : ℝ) / p with ht
  have w217079 : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 w573381.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, w035228, hM⟩ := w099461 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829
    w410659 w146387 w403273 w376242 hΔ hp hζ P hwv w626395 w573381.1 ν hν κ hκ (t + 1)
  have w428092 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have w549444 : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [w428092, w428092, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have w266882 : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, w549444, Matrix.one_mulVec]
  have w713276 : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := w266882 ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, w152810⟩ := w445303 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', w605354⟩ := w445303 0 p ![1, -1] (hne' 1)
  obtain ⟨w262360, w831488⟩ := hL 0 1 β β' w152810 w605354
  set B : ℕ → w012249 p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → w012249 p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, w731726⟩ := hM 0 a B (w713276 0) (by rw [w266882]; exact w152810)
  obtain ⟨D₂, w027689⟩ := hM 0 b B' (w713276 1) (by rw [w266882]; exact w605354)
  set m := max D₁ D₂ with hm
  have w371426 := w731726 (m + 1) (by omega)
  have w463963 := w027689 (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext w262360
  have hB1 : B 1 - B' 1 = (c : w012249 p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [w831488, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := w267276 P.e 0 a - w267276 P.e 0 b with hd
  have w554065 : (w258430 0 p : L) = 12 * p := by simp [w258430]
  have w759487 : algebraMap L Ω ((w258430 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((w258430 0 p : L) * w267276 P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have w043364 : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, w035228, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have w640605 := ν.map_le_sub w371426 w463963
  have w452616 : ν u = 0 := by
    rw [hu, ← w601570, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, w856366, zero_add]
    exact w089901
  have w107972 := w322107 ν w217079 w035228 w452616 w043364 w640605 (by linarith : t < t + 1)
  rw [← w759487, ν.map_mul, ν.map_pow, w035228, ← w601570, ν'.map_mul, w554065, w114016, zero_add] at w107972
  have w579870 : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at w107972
    exact WithTop.top_ne_coe w107972
  rw [w601570, hν d w579870, ← WithTop.coe_nsmul, ← WithTop.coe_add] at w107972
  have w688553 : (w698702 w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 w107972
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, w713276 0, w713276 1, ?_⟩
  rw [w835629 hwv]
  have w718960 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (w191320 (F := F) w : ℝ) * ((-w698702 v (w420111 W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (w698702 w d : ℝ) =
      ((p : ℝ) - 1) * ((w191320 (F := F) w : ℝ) * (w698702 v (w420111 W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * w688553 - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end w387988
