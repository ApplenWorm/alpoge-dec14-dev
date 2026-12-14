module
public import P.M58894
public import P.M27300
public import P.M71573
public import P.M33194
public import P.M44045

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure w966935 (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ v124024 F k L x n
  mem : algebraMap K L (h / w093574 F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem w966935.mul {h h' : K} (hh : R.w966935 F x z m h)
    (hh' : R.w966935 F x z n h') : R.w966935 F x z (m + n) (h * h') := by
  refine ⟨w720565 hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / w093574 F x z ^ (m + n) = h / w093574 F x z ^ m * (h' / w093574 F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] [IsGalois F k] [CharZero F] in
variable (F) in
theorem v967289.w938654 (hz : R.v967289 (algebraMap K L z)) : Transcendental F z :=
  (w621115 k L).1 hz.isSeparating.1

omit [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem v967289.w525488 (hx : Transcendental F x) (hz : R.v967289 (algebraMap K L z)) :
    w093574 F x z ≠ 0 := by
  intro h0
  have e := w567621 k L hx z
  rw [h0, map_zero] at e
  exact (w646193 (w798476 k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem w954605 (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / w093574 F x z ^ n ∈ v124024 F k L z n ↔ h ∈ v124024 F k L x n := by
  rw [v067581, v067581, map_div₀, map_pow, w567621 k L hx]
  exact (w616412 (w798476 k L hx) (w798476 k L hz) n _).symm

theorem v967289.w356437 (hx : Transcendental F x) (hz : R.v967289 (algebraMap K L z))
    (hz' : R.v967289 (algebraMap K L z')) :
    R.v055553 (algebraMap K L (w093574 F x z)) = R.v055553 (algebraMap K L (w093574 F x z')) := by
  have hX := w798476 k L hx
  rw [w567621 k L hx, w567621 k L hx,
    w534764 hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.w395458 hz'.mem hz'.w584032, mul_one]

theorem w152486 (hx : Transcendental F x) (hz : R.v967289 (algebraMap K L z))
    (hz' : R.v967289 (algebraMap K L z')) {h : K} :
    R.w966935 F x z n h ↔ R.w966935 F x z' n h := by
  have key : algebraMap K L (h / w093574 F x z ^ n) ∈ R.W ↔ algebraMap K L (h / w093574 F x z' ^ n) ∈ R.W := by
    simp only [w800039, map_div₀, map_pow, v967289.w356437 hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem w808210.w379442 {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ v124024 F k L x n)
    (ho : R.w808210 fun a => algebraMap K L (e a / w093574 F x z ^ n)) (c : ι → F) :
    R.w966935 F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / w093574 F x z ^ n = ∑ a, c a • (e a / w093574 F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (w808210.w390881 ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (w808210.w390881 ho c).2 hc

omit [IsAlgClosed w091031] in
theorem w920838.w783860 (h : R.w920838 K) (hx : Transcendental F x)
    (hz : R.v967289 (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (v124024 F k L x n))) F (v124024 F k L x n),
      (R.w808210 fun a => algebraMap K L ((e a : K) / w093574 F x z ^ n)) ∧
      ∀ c : Fin (finrank F (v124024 F k L x n)) → F,
        R.w966935 F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.w938654 F
  have hw : w093574 F x z ^ n ≠ 0 := pow_ne_zero _ (hz.w525488 hx)
  have := w116475 k L hzt n
  obtain ⟨e', w681963⟩ := h.w489723 (v124024 F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = w093574 F x z ^ n * g := fun g => rfl
  have w428092 : (v124024 F k L z n).map (φ : K →ₗ[F] K) = v124024 F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← w954605 hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / w093574 F x z ^ n, (w954605 hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ w428092
  have hr : finrank F (v124024 F k L z n) = finrank F (v124024 F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / w093574 F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.w808210 fun a => algebraMap K L ((e a : K) / w093574 F x z ^ n) := by
    convert w681963.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => w808210.w379442 (fun a => (e a).2) ho c⟩

theorem w920838.w211373 (h : R.w920838 K) (hx : Transcendental F x)
    (hz : R.v967289 (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ w236986 k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.w966935 F x z n (e a))
    (hgen : ∀ f, R.w966935 F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span w091031 (Set.range fun a => R.v711957 (algebraMap K L (e a / w093574 F x z ^ n))) =
      w943667 w091031 (R.v711957 (algebraMap K L z)) n := by
  obtain ⟨sp, w217862⟩ := h.v668769.w084390
  have hzt := hz.w938654 F
  have hw : w093574 F x z ^ n ≠ 0 := pow_ne_zero _ (hz.w525488 hx)
  rw [w217862.w805037 h.v668769 hz n]
  refine w217862.w358953 h (D := (n : ℤ) • w963748 k (algebraMap K L z))
    (E := v124024 F k L z n) ?_ (w420521 k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := w462582 hz.isSeparating hn hg
    omega
  · exact (w954605 hx hzt).2 (he i).mem_sections
  · intro f hf w784762
    have hf' : f * w093574 F x z ^ n ∈ v124024 F k L x n := by
      rw [← w954605 hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * w093574 F x z ^ n / w093574 F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / w093574 F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end v760493

end w439130.w250134
