module
public import P.M02932
public import P.M05017
public import P.M00266
public import P.M73159
public import P.M12982
public import P.M51352

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field.w093222
open w357961

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem w964675 {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (w107972 : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ w946848 : Ideal (𝓞 L), w946848.IsPrime → ((P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ 𝔓 → a ∉ w946848 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (w107972 _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (w107972 _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (w316566 2)
  have w158765 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have w350689 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => w158765 (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, w350689, w158765, ?_⟩
  · have h1 := (w107972 _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => w158765 ((w107972 _ ha0 2).2 h)
    omega
  · intro w946848 w104159 hp' _hne hmem
    have he : ε 2 ∈ w946848 := Ideal.pow_le_self two_ne_zero (hε0 2 w946848 w104159 hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ w946848 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact w946848.add_mem (w946848.sub_mem hmem (w946848.mul_mem_left _ he)) he
    exact w104159.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem w203260 {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (w350689 : a ∈ 𝔓) (w158765 : a ∉ 𝔓 ^ 2)
    (w452363 : ∀ w946848 : Ideal (𝓞 L), w946848.IsPrime → ((P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ 𝔓 → a ∉ w946848) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 w350689)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra w713276
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ w713276
    have hIm : I ≤ m := le_sup_left.trans hle
    have w022361 : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have w525960 : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (w525960 haI)
    by_cases w520378 : m = 𝔓
    · rw [w520378] at hIm
      exact w158765 (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact w452363 m hm.isPrime w022361 w520378 ham
  have w214098 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 w214098
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, w751113⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [w751113, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      calc x = (Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I)) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hPx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) w214098, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : v921748 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (w963359 : w005550 (h.A.pl p.1.P).T h.ω p.1.P p.1.v113605 u f)

include w963359 in
theorem w864928 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.w199037 p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.w857491 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * w322504.w553964 S) := by
  classical
  haveI : p.1.v113605.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.v001542 p.1.P := h.w483140 p.1.P
  have hε' : w265047 (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, w350689, w158765, w452363⟩ :=
    w964675 (P := p.1.P) p.1.v113605 w963359.val w963359.w086193 w963359.w873817 ε w316566 hε0
  have hnorm := w203260 (P := p.1.P) p.1.v113605 hcard a ha0 w350689 w158765 w452363
  have w073567 : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have w240723 := h.w697449 p.1.P S a ha0
  rw [hnorm] at w240723
  unfold v746865.w546686 at w240723
  rw [← h.w638201, Ext.w199194, h.v916809 S w073567] at w240723
  have w790301 := (h.A.w087250 p.1.P (h.e κ S)).1
  have hBs := h.w590016 p.1.P S
  have w974735 := w918381 (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have w821551 := w918381 (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := w221970 (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.w199037 p.1.P (h.e κ S) = B at w240723 w790301 hBs ⊢
  have w964279 : (h.A.pl p.1.P).T.rel B (w711097 (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S) := w240723
  have w795380 : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem w790301.1 w974735.1.1
  have w522182 : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem w790301.1 w821551.1.1
  have w247590 : (h.A.pl p.1.P).T.v229830 (B ⊓ u κ) := w790301.v467638 w974735.1
  have hX : w711097 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) := by
    have e := w433587 (h.A.pl p.1.P).T h.ω hT hε p.1.v113605 w963359.val w963359.w086193 w963359.w873817 w316566 hε0 hu
      (B ⊓ u κ) w795380 (w853742 hBs w974735.2) 0
      (by rw [neg_zero, v556251.w033000 w974735.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : w711097 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    w508343 (h.A.pl p.1.P).T h.ω hT hε p.1.v113605 w316566 hε0 hu' (B ⊓ u' κ) w522182
      (w853742 hBs w821551.2) 0 (by rw [neg_zero, v556251.w033000 w821551.1.1]; exact inf_le_right) a w452363
  have hsplit := w021222 (h.A.pl p.1.P).T h.ω hT hε hu hu' B w790301.1 hBs w790301.2.1
  have w428092 : w711097 (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : w711097 (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        w711097 (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ w711097 (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      v747052.Sub.v732127 _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [w428092] at w964279
  have w427360 : (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.w181628 1 zero_le_one _ w795380
  have w952100 : (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.w647272 1 _ w795380) w522182
  have w791686 : w937777 (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← w428092]
    exact w118337 _ hBs
  have w204268 : (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (w427360.trans inf_le_left) inf_le_left).trans w790301.2.1
  have hrel := w044494 (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ w790301.1 hBs w790301.2.1 w952100 w791686 w204268
  have hm1 : ((h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (w427360.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have w304552 : ((h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (w427360.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, w304552, w289466.w616425, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.w857491 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.w857491 1 (B ⊓ u κ)) := by
    apply w289466.v518576
    rw [inf_eq_right.2 w427360]
    apply le_antisymm
    · rw [← w247590.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((v556251.w369498 1 w974735.1.1 v556251.w909028).2 w974735.1.2.1)
    · exact le_inf w427360 ((v556251.w369498 1 w795380 w974735.1.1).2 inf_le_right)
  rw [hcong, ← hrel, w964279, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end w883580.Field.w093222
