import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M45720

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w163073 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma w509318 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [w163073]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma w757183 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have w477261 : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [w163073, FractionalIdeal.count_coe F v w477261, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr w477261) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma w138945 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma w659187 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := w757183 v 1 x hx
  rw [pow_one] at h1
  have h0 := w509318 v x
  rw [h1]
  push_cast
  omega

theorem w471137 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ w186004 F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have w713276 : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have w487132 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := w138945 v (b : F) (y : F) b.ne_zero (w487132 y (w713276 y hy))
      rw [hxy, (w659187 v x (w713276 x hx)).mpr hx,
        (w659187 v y (w713276 y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, w138945 v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have w579870 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have w418463 : (d : F) ≠ 0 := w487132 d w579870
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have w143865 : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero w418463 this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (w509318 v d)).symm⟩
    have w621878 : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, w138945 v _ _ a.ne_zero w418463, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (w757183 v e d w579870).mpr he.ge
    have w763371 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (w757183 v (e + 1) d w579870).mp h'
      rw [he] at this
      push_cast at this
      omega
    have w683593 : n ∈ v.asIdeal ^ e := (w757183 v e n w143865).mpr w621878.ge
    obtain ⟨J, w513829⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply w763371
      rw [← Ideal.dvd_span_singleton, w513829, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, w100784, w883883⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := w513829 ▸ Ideal.mul_mem_mul w683593 w100784
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ w418463
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := w713276 y w883883
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (w487132 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← w659187 v x hx0, ← hay, w138945 v _ _ a.ne_zero (w487132 y hy0), h,
        (w659187 v y hy0).mpr w883883, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, w883883, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end v502187

end w836705

end w507089

end v648205
