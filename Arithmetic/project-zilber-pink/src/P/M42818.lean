module
public import P.M11735
public import P.M57117
public import P.M51352
public import P.M07834
public import P.M76750

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w483677 [IsDedekindDomain O] {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (w107972 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (w557112 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.v857391 (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : w265047 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := w090957 T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (w107972 _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (w107972 _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with w112074
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (w316566 2)
  have w350689 : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [w112074]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have w158765 : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [w112074]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (w316566 2)))
  have ha' : ∀ w946848 : Ideal O, w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → a ∉ w946848 := by
    intro w946848 w104159 hP' w713276 h
    have h2 : ε 2 ∈ w946848 := Ideal.pow_le_self two_ne_zero (hε0 2 w946848 w104159 hP' w713276)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [w112074]; ring
    exact w104159.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ w946848.sub_mem h (w946848.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => w158765 (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (w107972 a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => w158765 ((w107972 a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have w455385 : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := w918381 T ω hT hε hu (κ := κ)
  have w861016 := w918381 T ω hT hε' hu' (κ := κ)
  have hA : w711097 T ω a (u κ) = T.w857491 1 (u κ) := by
    have h := w433587 T ω hT hε 𝔓 val w107972 hP w316566 hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, v556251.w033000 hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : w711097 T ω a (u' κ) = u' κ :=
    w508343 T ω hT hε 𝔓 w316566 hε0 hu' (u' κ) w455385 w861016.2 0
      (le_of_eq (by rw [neg_zero, v556251.w033000 w455385])) a ha'
  obtain ⟨hsup, hinf⟩ := w221970 T ω hT hε hu hu' (κ := κ)
  have w399561 : T.w857491 1 (u κ) ≤ u κ := T.w181628 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (v675756 ω (a • (1 : Matrix κ κ O))) = T.w857491 1 (u κ) ⊔ u' κ := by
    rw [← hsup, v747052.Sub.v732127]
    exact congrArg₂ (· ⊔ ·) hA hB
  have w469651 : u κ ⊓ (T.w857491 1 (u κ) ⊔ u' κ) = T.w857491 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ w399561, inf_comm, hinf, sup_bot_eq]
  have w064738 : T.rel (u κ) (T.w857491 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.w857491 1 (u κ) ⊔ u' κ) :=
    w289466.v518576 _ ((hpu.1.2.2 1 zero_le_one).trans w469651.symm)
  have w813154 : T.rel (T.o.pow (κ × D)) (T.w857491 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.w857491 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.w857491 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 w399561, hsup]
    rw [e, w289466.w899563]
  have w573381 := w361494.w417997 ω P 𝔓 f hcard a w350689 w158765 ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at w573381; omega
  have hd := w361494.w795864 ω (κ := κ) a
  have w579870 : (v675756 ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have w624778 : padicValInt P (v675756 ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at w573381
    rw [w573381]
  have key := w557112 (v675756 ω (a • (1 : Matrix κ κ O))) w579870
  rw [hao, w813154, w624778] at key
  unfold v556251.v857391
  rw [w064738, key, ENNReal.toReal_natCast]
  push_cast
  ring

end w883580.Field
