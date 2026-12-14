module

public import P.M82155
public import P.M26652
public import P.M21290
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace w243448

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def w747521 (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem w795123 {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (w747521 l x y z w) = w747521 l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [w747521, map_prod]

def w053375 (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def w917991 (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem w959397 (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (w053375 R c) = w053375 S c := by
  ext n; simp [w053375]

theorem w745435 (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (w917991 c ζ l b) = w917991 c (φ ζ) l b := by
  ext n; simp [w917991]

theorem w032627 (c : ℕ → ℤ) (l b : ℕ) : w917991 c (1 : R) l b = w053375 R c := by
  ext n; simp [w917991, w053375]

theorem w437605 (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    w747521 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold w747521
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def w714972 : Subring (PowerSeries ℂ) where
  carrier := {f | ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  add_mem' {f g} hf hg r h0 h1 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hf r h0 h1).add (hg r h0 h1))
    rw [map_add, ← add_mul]
    gcongr
    exact norm_add_le _ _
  neg_mem' {f} hf r h0 h1 := by simpa using hf r h0 h1
  mul_mem' {f g} hf hg r h0 h1 := by
    have key := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n) (g := fun n ↦ ‖PowerSeries.coeff n g‖ * r ^ n)
      (by simpa [abs_of_nonneg h0] using hf r h0 h1) (by simpa [abs_of_nonneg h0] using hg r h0 h1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) key
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖) * r ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * r ^ p.1 * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]
          ring
      _ ≤ _ := Real.le_norm_self _

variable {u : ℂ}

theorem w420783 {f : PowerSeries ℂ} (hf : f ∈ w714972)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def w586126 (u : ℂ) (hu : ‖u‖ < 1) : w714972 →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (w420783 f.2 hu) (w420783 g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (w420783 f.2 hu).of_norm.tsum_add
      (w420783 g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem w629420 (hu : ‖u‖ < 1) (f : w714972) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (w586126 u hu f) :=
  (w420783 f.2 hu).of_norm.hasSum

theorem w101948 : (PowerSeries.X : PowerSeries ℂ) ∈ w714972 :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem w620962 :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem w655292 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ w714972) : PowerSeries.expand k hk f ∈ w714972 := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem w330082 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem w965412 {f g : PowerSeries ℂ} (hf : f ∈ w714972)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ w714972 :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem w154199 {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ w714972 := by
  intro r h0 h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, r < ‖Function.Periodic.qParam 1 τ‖ := by
    have hy0 : (0 : ℝ) < (1 - r) / 16 := by linarith
    refine ⟨⟨((1 - r) / 16 : ℝ) * Complex.I, by simpa using hy0⟩, ?_⟩
    rw [Function.Periodic.norm_qParam]
    calc r < -2 * Real.pi * ((1 - r) / 16) / 1 + 1 := by nlinarith [Real.pi_le_four]
      _ ≤ Real.exp (-2 * Real.pi * ((1 - r) / 16) / 1) := Real.add_one_le_exp _
      _ = _ := by simp
  set s := ‖Function.Periodic.qParam 1 τ‖
  have hs0 : 0 < s := h0.trans_lt hτ
  have ht := (h τ).tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r / s) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hτ)) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  rw [norm_mul, norm_pow] at hn
  rw [Real.norm_of_nonneg (by positivity), PowerSeries.coeff_mk]
  calc ‖a n‖ * r ^ n = ‖a n‖ * s ^ n * (r / s) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ 1 * (r / s) ^ n := by gcongr
    _ = (r / s) ^ n := one_mul _

end Disc

section Expansion

theorem w025816 (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ w579006 l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have w181343 : w579006 l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [w231995, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨w437290, -, w700477⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, w437290.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (w437290.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [w181343, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem w135880 (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * w695924 τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (w747521 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (w053375 ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (w053375 ℂ c)))
        (fun b ↦ w917991 c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ w579006 l, (w695924 τ - w695924 (w476284 x τ))) +
          (w695924 τ ^ l - w695924 τ) ^ 2)) := by
  have w308160 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l w308160
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with w954161
  have w448414 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w308160
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have w513829 : w053375 ℂ c ∈ w714972 := w154199 fun τ ↦ (hc τ).summable
  have hE := w655292 w308160 w513829
  have w004449 := w655292 w308160 hE
  have hW (b : ℕ) : w917991 c ζ l b ∈ w714972 :=
    w965412 w513829 fun n ↦ by
      simp [w917991, w053375, hprim.norm'_eq_one w308160]
  let w305071 : w714972 := w747521 l ⟨_, w101948⟩ ⟨_, hE⟩ ⟨_, w004449⟩
    fun b ↦ ⟨_, hW b⟩
  have w825365 := w795123 (l := l) w714972.subtype ⟨_, w101948⟩
    ⟨_, hE⟩ ⟨_, w004449⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at w825365
  rw [← w825365]
  convert w629420 hT w305071 using 1
  have w857003 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ w579006 l :=
    w231995.mpr ⟨mul_one l, w308160, zero_lt_one⟩
  have w597214 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ w579006 l :=
    w231995.mpr ⟨one_mul l, w308160, hb⟩
  have w094685 : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [w954161, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have w017274 : Function.Periodic.qParam 1 (w476284 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [w954161, Function.Periodic.qParam, w038588 w857003, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have w713750 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (w476284 (1, b, l) τ) = ζ ^ b * T := by
    simp only [w954161, ζ, Function.Periodic.qParam, w038588 (w597214 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have w543558 : w586126 T hT ⟨_, w101948⟩ = T :=
    (w629420 hT _).unique w620962
  have w694725 : w586126 T hT ⟨_, hE⟩ = T ^ l * w695924 τ :=
    (w629420 hT _).unique <| w330082 w308160 <| by
      simpa [w053375, w094685] using hc τ
  have w968608 : w586126 T hT ⟨_, w004449⟩ = (T ^ l) ^ l * w695924 (w476284 (l, 0, 1) τ) :=
    (w629420 hT _).unique <| w330082 w308160 <| w330082 w308160 <| by
      simpa [w053375, w017274] using hc (w476284 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have w484984 (b : ℕ) (hb : b < m + 1) :
      w586126 T hT ⟨_, hW b⟩ = T * w695924 (w476284 (1, b, m + 1) τ) := by
    refine (w629420 hT _).unique ?_
    have := (hc (w476284 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [w713750 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [w917991, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * w695924 (w476284 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * w695924 (w476284 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [w795123, w543558, w694725, w968608, w025816 hl]
  unfold w747521
  simp only [Nat.add_sub_cancel]
  have w728137 : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * w695924 τ - T ^ m * w586126 T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (w695924 τ - w695924 (w476284 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (w695924 τ - w695924 (w476284 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [w484984 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [w728137]
  ring

theorem w507940 (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (w747521 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (w053375 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (w053375 _ c)))
        (fun b ↦ w917991 c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have w877052 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have w633280 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, w877052] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr w633280
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (w747521 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (w053375 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (w053375 _ c)))
        (fun b ↦ w917991 c ζ l b)) =
      PowerSeries.map ι (w747521 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (w053375 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (w053375 _ c)))
        (fun _ ↦ w053375 _ c)) := by
    simp only [w795123, PowerSeries.map_expand, PowerSeries.map_X, w959397,
      w745435, w877052, w032627]
  rw [h, w437605 hl, map_zero, map_zero]

end Expansion

theorem w344509 (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        w747391 l (2 * l * l) c fun τ ↦
          (∏ x ∈ w579006 l, (w695924 τ - w695924 (w476284 x τ))) +
            (w695924 τ ^ l - w695924 τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := w054570
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, w507940 hl c rfl, fun τ ↦ ?_⟩
  convert w135880 hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, w795123]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, w959397, w745435]
  rfl

end w243448
