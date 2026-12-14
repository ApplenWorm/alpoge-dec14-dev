module
public import P.M44901
public import P.M29208
public import P.M44806
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w883580.Field

section w843045
variable {L : Type} [Field L] [NumberField L]

theorem w213609 {P : Nat.Primes} (hG : w767388 L P) {𝔓 : Ideal (𝓞 L)} (w999793 : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ w293067 : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (w293067 n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((w293067 (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = w293067 n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have w715282 : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have w563765 : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    w715282.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have w257393 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨w999793, ⟨w563765⟩⟩
  have := v139016 hPp w257393
  have := w257393.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := v147938 w257393
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => w883580.Field.w123140 (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have w051675 : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 w051675
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem w310184 {P : Nat.Primes} (hP : (P : ℕ) ∈ w844987 L) : w767388 L P := by
  obtain ⟨_, h1⟩ := hP
  unfold w761053 at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem w831470 {P : Nat.Primes} (hP : (P : ℕ) ∈ w844987 L) {𝔓 : Ideal (𝓞 L)}
    (w999793 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (w180791 hP w999793).1

end w843045

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w232047 (w467740 : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ w467740, w767388 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ w467740)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (w213609 (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def w067962 (w467740 : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ w467740, w767388 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : w178017 L :=
  { w with
    w467740 := w467740
    w564355 := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (w637941 P)).comp (w232047 w467740 𝔓 h P hP 1)
    w834790 := w232047 w467740 𝔓 h
    w088361 := fun P hP n a => (w213609 (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    w850014 := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (w467740 : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ w467740, w767388 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem w253222 : (w.w067962 w467740 𝔓 h).tov166225 = w.tov166225 := rfl

@[simp] theorem w547612 : (w.w067962 w467740 𝔓 h).w809109 = w.w809109 := rfl

@[simp] theorem w248319 : (w.w067962 w467740 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem w615999 : (w.w067962 w467740 𝔓 h).v886128 = w.v886128 := rfl

@[simp] theorem w530453 : (w.w067962 w467740 𝔓 h).w467740 = w467740 := rfl

theorem w113673 (P : Nat.Primes) (hP : P ∈ w467740) (n : ℕ) :
    RingHom.ker ((w.w067962 w467740 𝔓 h).w834790 P hP n) = 𝔓 P ^ n :=
  (w213609 (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem w482857 {P : Nat.Primes} (hP : P ∈ w467740) (n : ℕ) (a : 𝓞 L) :
    (w.w067962 w467740 𝔓 h).w293067 P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.w067962 w467740 𝔓 h).w467740 := hP
  rw [← w113673 w w467740 𝔓 h P hP n, RingHom.mem_ker]
  simp only [w178017.w293067, dif_pos hP']
  rfl

end w178017

end w883580.Field.v690086
