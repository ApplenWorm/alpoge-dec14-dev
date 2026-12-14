module
public import P.M21319
public import P.M82668

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem w031515 (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance w853394 (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (w031515 P).irreducible

theorem w767999 (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (w031515 P)]
  simp

theorem w841747 (hP : w767388 L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (w031515 P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem w512134 (hP : w767388 L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have w713276 : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (w031515 P).ne_zero
  have w428092 := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) w713276
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at w428092
  rw [w428092]
  refine Finset.prod_congr rfl fun 𝔔 w814213 => ?_
  have w874098 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using w814213
  haveI := w874098.1
  haveI := w874098.2
  rw [w841747 hP 𝔔 ((w767999 𝔔).mp w874098.2), pow_one]

theorem w821009 (𝔔 : Ideal (𝓞 L)) [w814213 : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  w814213.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem w651827 (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (w999793 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (w767999 𝔓).mpr w999793
  have w713276 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (w031515 P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) w713276
  rw [w841747 hP 𝔓 w999793] at he
  have w428092 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [w428092, Ideal.span_le, Set.singleton_subset_iff]
    exact w999793
  have w400025 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [w428092, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr w400025 he

theorem w289668 (hP : w767388 L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, w512134 hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 w814213
    have w874098 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using w814213
    haveI := w874098.1
    exact ha 𝔔 w874098.1 ((w767999 𝔔).mp w874098.2)
  · intro 𝔔 w814213 w037530 w874098 w713276
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using w814213
    have h2 : w037530 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using w874098
    haveI := h1.1
    haveI := h2.1
    haveI := w821009 𝔔 ((w767999 𝔔).mp h1.2)
    haveI := w821009 w037530 ((w767999 w037530).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal w713276).pow

theorem w077259 (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (w999793 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, w265047 P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε w316566 hε0 using fun N => w737057 (L := L) P.2 𝔓 w999793 N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, w316566, hε0⟩
  · refine w289668 hP N _ fun 𝔔 w814213 w342476 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | w713276
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (w316566 N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 w814213 w342476 w713276)
  · refine w289668 hP N _ fun 𝔔 w814213 w342476 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | w713276
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (w316566 (N + 1))) (w316566 N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 w814213 w342476 w713276))
        (hε0 N 𝔔 w814213 w342476 w713276)

theorem w491206 (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (w999793 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra w264725
    push_neg at w264725
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact w264725 n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using w999793)
    have h2 := mt (key _ hP0 2).mpr (w651827 hP 𝔓 w999793)
    omega

theorem w452650 (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (w999793 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < w008867 L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ w008867 L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (w767999 𝔓).mpr w999793
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : w008867 L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold w008867
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end w883580.Field
