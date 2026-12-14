import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w665791
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : w801563 j →ₐ[F] F⸨X⸩} {μ : F}

theorem v042732 (c : F) (a : w801563 j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, w705092.w541206.w075639]

theorem v730958 (h : w374000 g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : w801563 j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, v042732 c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem w130155 (hg : 0 < g) (h : w374000 g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (w801563 j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := v730958 h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, w109136, w463820, int⟩ := v730958 h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, w463820, one_mul]; exact one_ne_zero),
          ord, w109136]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, w463820, one_mul]

theorem w673977 {O : ValuationSubring F} (B : Subalgebra O.toSubring (w801563 j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : w801563 j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [v042732, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}

def w560990 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem w988477 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (w560990 ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem w848544 (b : B) : w560990 O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def w721285 : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := w988477 O.subtype Subtype.val_injective (by
    rw [w848544, map_one]; exact map_one ι)
  map_mul' a b := w988477 O.subtype Subtype.val_injective (by
    rw [map_mul, w848544, w848544, w848544]; exact map_mul ι a.1 b.1)
  map_zero' := w988477 O.subtype Subtype.val_injective (by
    rw [w848544, map_zero]; exact map_zero ι)
  map_add' a b := w988477 O.subtype Subtype.val_injective (by
    rw [map_add, w848544, w848544, w848544]; exact map_add ι a.1 b.1)

def v040221 : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (w560990 (IsLocalRing.residue O)).comp (w721285 hO hB)

include hO hB in
theorem w973048 (b : B) (n : ℤ) :
    (v040221 hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem v345700 (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem w149667 (b : B) : v040221 hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [w973048, HahnSeries.coeff_zero] at this
    exact (v345700 hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [w973048, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((v345700 hO _).2 (h n))

include hB in
theorem v944768 (c : F) (hc : w c ≤ 1) {b : w801563 j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [v042732, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem w321410 (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (v345700 hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem w850787 (hϖ : Irreducible ϖ) {b : w801563 j} (hb : b ∈ B)
    (h0 : v040221 hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine w673977 B hB _ b fun m => ?_
  have hm := (v345700 hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((w149667 hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem w577413 (hϖ : Irreducible ϖ)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤) (a : w801563 j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have w857491 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (w321410 hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (w801563 j)) := w477261 ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (v944768 hB _ (w857491 _) hm) (v944768 hB _ (w857491 _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact v944768 hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have w498911 : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w498911 hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine v944768 hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem w073161 (hϖ : Irreducible ϖ)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤) {a d : w801563 j} (hd : d ∈ B)
    (w579870 : v040221 hO hB ⟨d, hd⟩ ≠ 0) (w437290 : a * d ∈ B) : a ∈ B := by
  classical
  have ex := w577413 hO hB hϖ w477261 a
  obtain ⟨m, hm, w159613⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have w857491 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (w321410 hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have w055743 : v040221 hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := w850787 hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact w159613 k (by omega) this
  refine absurd ?_ (mul_ne_zero w055743 w579870)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), v944768 hB _ (w857491 _) w437290⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, w149667]
  intro n
  rw [v042732, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 w437290 n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (w321410 hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem w500608 {b d : w801563 j} (hb : b ∈ B) (hd : d ∈ B) (w055743 : v040221 hO hB ⟨b, hb⟩ ≠ 0)
    (w579870 : v040221 hO hB ⟨d, hd⟩ ≠ 0) : v040221 hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change v040221 hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero w055743 w579870

include hO hB in
theorem v815277 (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : w801563 j} (hb : b ∈ B)
    (w277002 : b ≠ 0) : ∃ (k : ℕ) (b' : w801563 j) (hb' : b' ∈ B), v040221 hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact w277002 (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (w321410 hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, v042732, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (w321410 hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have w047994 : P (Nat.findGreatest P N + 1) := ⟨_, w850787 hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ w047994).le w047994
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem w018560 (r : F) (x : w801563 j) :
    ((r • x : w801563 j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem w641958 : v040221 hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change v040221 hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def w221625 (f : K) : Prop := ∃ (b d : w801563 j) (_ : b ∈ B) (hd : d ∈ B),
  v040221 hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def w122141 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤)
    (w762077 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ w801563 j ∧ j (c * f) ∈ w801563 j) :
    ValuationSubring K where
  carrier := {f | w221625 hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, w579870, e⟩ ⟨b', d', hb', hd', w364810, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      w500608 hO hB hd hd' w579870 w364810, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, w641958 hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, w579870, e⟩ ⟨b', d', hb', hd', w364810, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', w500608 hO hB hd hd' w579870 w364810, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, w641958 hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, w579870, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, w579870, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases w085608 : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, w641958 hO hB, by simp [w085608]⟩
    obtain ⟨c, c0, hc, hcf⟩ := w762077 f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have w857491 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (w321410 hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have w709742 : j f ≠ 0 := (map_ne_zero _).2 w085608
    have w565140 : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := w577413 hO hB hϖ w477261 ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := w577413 hO hB hϖ w477261 ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : w801563 j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact v944768 hB _ (w857491 _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : w801563 j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact v944768 hB _ (w857491 _) h₂
    have w864536 : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : w801563 j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [w018560] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) w565140 this
    have w750947 : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : w801563 j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [w018560] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 w085608)) this
    obtain ⟨k, d', hd', w453976, w644468⟩ := v815277 hO hB hϖ hι hd₀ w864536
    obtain ⟨l, b', hb', w878976, w779527⟩ := v815277 hO hB hϖ hι hb₀ w750947
    have w340981 := congrArg Subtype.val w644468
    have eb' := congrArg Subtype.val w779527
    rw [w018560, w018560] at w340981 eb'
    simp only [map_pow] at w340981 eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← w340981, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with w794563 | w794563
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', v944768 hB _ (w857491 _) hb', hd', w453976, ?_⟩
      rw [w018560, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', v944768 hB _ (w857491 _) hd', hb', w878976, ?_⟩
      rw [w018560, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ w709742]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem w929010 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤)
    (w762077 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ w801563 j ∧ j (c * f) ∈ w801563 j)
    (f : K) (a : w801563 j) (e : j f = a) : a ∈ B ↔ f ∈ w122141 hO hB hϖ hι w477261 w762077 := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, w641958 hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, w579870, e'⟩
    refine w073161 hO hB hϖ w477261 hd w579870 ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem w957026 (c : F) : algebraMap F (w801563 j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, w705092.w541206.w752861]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem w620671 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤)
    (w762077 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ w801563 j ∧ j (c * f) ∈ w801563 j) (c : F) :
    algebraMap F K c ∈ w122141 hO hB hϖ hι w477261 w762077 ↔ w c ≤ 1 := by
  rw [← w929010 hO hB hϖ hι w477261 w762077 _ (algebraMap F (w801563 j) c)
    (j.commutes c), w957026 hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem w539188 (c : O) (hc : algebraMap F (w801563 j) c.1 ∈ B) :
    v040221 hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (w801563 j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, w705092.w541206.w752861]
  rw [w705092.w541206.w752861]
  ext n
  rw [w973048]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def w550061 : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (v040221 hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (w957026 hB c.1).2 ((hO _).1 c.2)⟩, w539188 hO hB c _⟩

def w580973 : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (v040221 hO hB))

instance w399795 : Algebra (ResidueField O) (w580973 hO hB) :=
  (w580973 hO hB).algebra

open Classical in
def w378006 (f : K) : (ResidueField O)⸨X⸩ :=
  if h : w221625 hO hB f then
    v040221 hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      v040221 hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem w781833 {f : K} {b d : w801563 j} (hb : b ∈ B) (hd : d ∈ B)
    (w579870 : v040221 hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    w378006 hO hB f = v040221 hO hB ⟨b, hb⟩ / v040221 hO hB ⟨d, hd⟩ := by
  have h : w221625 hO hB f := ⟨b, d, hb, hd, w579870, e⟩
  rw [w378006, dif_pos h]
  obtain ⟨hb₁, hd₁, w295110, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff w295110 w579870, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : w801563 j) : F⸨X⸩) * e

theorem w324243 {b d : w801563 j} (hb : b ∈ B) (hd : d ∈ B) :
    v040221 hO hB ⟨b * d, B.mul_mem hb hd⟩ = v040221 hO hB ⟨b, hb⟩ * v040221 hO hB ⟨d, hd⟩ := by
  exact (v040221 hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem w368787 {b d : w801563 j} (hb : b ∈ B) (hd : d ∈ B) :
    v040221 hO hB ⟨b + d, B.add_mem hb hd⟩ = v040221 hO hB ⟨b, hb⟩ + v040221 hO hB ⟨d, hd⟩ := by
  exact (v040221 hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem w615944 : v040221 hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem w053759 : v040221 hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def w255355 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤)
    (w762077 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ w801563 j ∧ j (c * f) ∈ w801563 j) :
    w122141 hO hB hϖ hι w477261 w762077 →+* w580973 hO hB where
  toFun f := ⟨w378006 hO hB f.1, by
    obtain ⟨b, d, hb, hd, w579870, e⟩ := f.2
    rw [w781833 hO hB hb hd w579870 e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change w378006 hO hB 1 = 1
    rw [w781833 hO hB B.one_mem B.one_mem (w641958 hO hB) (by simp), w053759, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, w579870, e⟩ := f.2
    obtain ⟨b', d', hb', hd', w364810, e'⟩ := f'.2
    change w378006 hO hB (f.1 * f'.1) = w378006 hO hB f.1 * w378006 hO hB f'.1
    rw [w781833 hO hB hb hd w579870 e, w781833 hO hB hb' hd' w364810 e',
      w781833 hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (w500608 hO hB hd hd' w579870 w364810)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      w324243 hO hB hb hb', w324243 hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change w378006 hO hB 0 = 0
    rw [w781833 hO hB B.zero_mem B.one_mem (w641958 hO hB) (by simp), w615944, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, w579870, e⟩ := f.2
    obtain ⟨b', d', hb', hd', w364810, e'⟩ := f'.2
    change w378006 hO hB (f.1 + f'.1) = w378006 hO hB f.1 + w378006 hO hB f'.1
    rw [w781833 hO hB hb hd w579870 e, w781833 hO hB hb' hd' w364810 e',
      w781833 hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (w500608 hO hB hd hd' w579870 w364810)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      w368787 hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), w324243 hO hB hb hd',
      w324243 hO hB hb' hd, w324243 hO hB hd hd', div_add_div _ _ w579870 w364810,
      mul_comm (v040221 hO hB ⟨d, hd⟩) (v040221 hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem w160703 (x : (ResidueField O)⸨X⸩) : x ∈ w580973 hO hB ↔
    ∃ b d : B, v040221 hO hB d ≠ 0 ∧ x = v040221 hO hB b / v040221 hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (v040221 hO hB)) ≤ w550061 hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : v040221 hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem w698065 {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (v040221 hO hB b).order = (ι b.1).order ∧ (v040221 hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (v040221 hO hB b).coeff (ι b.1).order = 1 := by
    rw [w973048]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have w575353 : v040221 hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 w575353
  rw [w973048] at this
  apply this
  have : (⟨(ι b.1).coeff (v040221 hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤)
  (w762077 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ w801563 j ∧ j (c * f) ∈ w801563 j)

include hϖ hι w477261 w762077 in
theorem w516329 {f : K} {a : w801563 j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ w122141 hO hB hϖ hι w477261 w762077) :
    ((w255355 hO hB hϖ hι w477261 w762077 ⟨f, hf⟩ : w580973 hO hB) : (ResidueField O)⸨X⸩) =
      v040221 hO hB ⟨a, ha⟩ := by
  change w378006 hO hB f = _
  rw [w781833 hO hB ha B.one_mem (w641958 hO hB) (by simp [e]), w053759, div_one]

include hϖ hι w477261 w762077 in
theorem w331218 (hreg : ∀ y : w801563 j, ∃ f : K, j f = y) :
    Function.Surjective (w255355 hO hB hϖ hι w477261 w762077) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (w160703 hO hB x).1 hx
  · obtain ⟨w579870, rfl⟩ := h
    obtain ⟨fb, w779527⟩ := hreg b.1
    obtain ⟨fd, w644468⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => w579870 (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, w779527, w644468, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ w122141 hO hB hϖ hι w477261 w762077 := ⟨b.1, d.1, b.2, d.2, w579870, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change w378006 hO hB (fb / fd) = _
    rw [w781833 hO hB b.2 d.2 w579870 e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι w477261 w762077 in
theorem w696723 :
    w255355 hO hB hϖ hι w477261 w762077 '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (w580973 hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (w620671 hO hB hϖ hι w477261 w762077 c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [w516329 hO hB hϖ hι w477261 w762077 ((w957026 hB c).2 hc) (j.commutes c) hf,
      w539188 hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (w620671 hO hB hϖ hι w477261 w762077 c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [w516329 hO hB hϖ hι w477261 w762077 ((w957026 hB c.1).2 hc) (j.commutes _) hf,
      w539188 hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem w711501 :
    Field.w084354.w778095 (w580973 hO hB).val (w550061 hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (w160703 hO hB f.1).1 f.2
  · obtain ⟨w579870, e⟩ := h
    refine ⟨v040221 hO hB d, ⟨d, rfl⟩, w579870, ?_⟩
    change v040221 hO hB d * f.1 ∈ w550061 hO hB
    rw [e, mul_div_cancel₀ _ w579870]
    exact ⟨b, rfl⟩
  · refine ⟨1, (w550061 hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ w550061 hO hB
    rw [h, mul_zero]
    exact (w550061 hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem w453535 [NumberField F] (before : w625153) (single : w912831)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (w801563 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : w782387 F K g) (ht : ∃ t, (j t).order = 1)
    (h : w374000 g w ι μ) (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤)
    (w658876 : w738162.w060579 g (w550061 hO hB)) (normal : IsIntegrallyClosed (w550061 hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), v264124 g w j φ ∧
      ∀ f (a : w801563 j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.w160900 F K g j hgen ht
  have gp := before.w658876 F K g j hgen ht
  have hreg : ∀ y : w801563 j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have w762077 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ w801563 j ∧ j (c * f) ∈ w801563 j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra w713276
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => w713276 (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := w130155 hg h B hB (2 * g) le_rfl
  obtain ⟨w425015, hoff, w253056⟩ := (pl.1 a.1).1 a.2
  have hφ : w425015 ∈ w122141 hO hB hϖ hι w477261 w762077 :=
    (w929010 hO hB hϖ hι w477261 w762077 w425015 a w253056).1 ha
  have w471314 : (j w425015).order = -((2 * g : ℕ) : ℤ) := by
    rw [w253056, ← (h.2.1 a).1, ord]
  refine ⟨w122141 hO hB hϖ hι w477261 w762077, ⟨w425015, hφ⟩, ⟨?_, hoff, by rw [w471314]; omega⟩,
    fun f a' e => w929010 hO hB hϖ hι w477261 w762077 f a' e⟩
  have R := before.w653205 (ResidueField O) (w580973 hO hB) g (w580973 hO hB).val
    (w550061 hO hB) w658876 normal (w711501 hO hB)
  have w973590 := w516329 hO hB hϖ hι w477261 w762077 ha w253056 hφ
  have w177364 : ((w580973 hO hB).val (w255355 hO hB hϖ hι w477261 w762077 ⟨w425015, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((w255355 hO hB hϖ hι w477261 w762077 ⟨w425015, hφ⟩ : w580973 hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [w973590, (w698065 hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have w024830 := before.w160900 (ResidueField O) (w580973 hO hB) g (w580973 hO hB).val R.1 R.2.1
  have w566051 : Field.w096939 (w580973 hO hB).val (w255355 hO hB hϖ hι w477261 w762077 ⟨w425015, hφ⟩) := by
    have mem : (w580973 hO hB).val (w255355 hO hB hϖ hι w477261 w762077 ⟨w425015, hφ⟩) ∈
        w801563 (w580973 hO hB).val := by
      rw [R.2.2]
      change ((w255355 hO hB hϖ hι w477261 w762077 ⟨w425015, hφ⟩ : w580973 hO hB) :
        (ResidueField O)⸨X⸩) ∈ w550061 hO hB
      rw [w973590]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (w024830.1 _).1 mem
    rwa [show f' = w255355 hO hB hϖ hι w477261 w762077 ⟨w425015, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht w425015 (2 * g) hoff w471314 (by omega)
  have s2 := single (ResidueField O) (w580973 hO hB) g (w580973 hO hB).val R.1 R.2.1 _ (2 * g)
    w566051 w177364 (by omega)
  refine ⟨ResidueField O, w580973 hO hB, inferInstance, inferInstance, inferInstance,
    w255355 hO hB hϖ hι w477261 w762077, fun c => w620671 hO hB hϖ hι w477261 w762077 c,
    w331218 hO hB hϖ hι w477261 w762077 hreg, w696723 hO hB hϖ hι w477261 w762077, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : w580973 hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [w973590, (w698065 hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [w705092.w541206.w752861] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing w541206

set_option maxHeartbeats 800000 in
theorem w973904 [NumberField F] (before : w625153) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (w801563 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : w782387 F K g) (ht : ∃ t, (j t).order = 1) (h : w374000 g w ι μ)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤) :
    ∃ D : w569116 O.toSubring g, D.v225906 ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.w658876 F K g j hgen ht
  have hA : w738162.w060579 g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ w801563 j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, w050874⟩ := (before.cells.w930249.w811665 F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, w378662, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := v730958 h hk
      refine ⟨ι a, w050874 ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := w050874 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := w577413 hO hB hϖ w477261 x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [v042732] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, w378662.trans w050874⟩

end

section
open IsLocalRing w541206
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem w910029 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (w560990 ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem w372111 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    w560990 ρ (c • y) = ρ c • w560990 ρ y := by
  ext n
  rw [w910029, HahnSeries.coeff_smul, HahnSeries.coeff_smul, w910029, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem w449616 {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem w950761 (before : w625153) {D : w569116 O.toSubring g}
    (hD : D.v225906) (w378662 : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have w283160 := before.cells.w930249.w814691 O.toSubring g D hD
  have w221899 := w283160.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.w930249.w814691 F g _ w221899.1
  constructor
  · intro hy
    have hm : w560990 (algebraMap O.toSubring F) y ∈ ι.range := w378662 ▸ w221899.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [w283160.1]
    apply w988477 (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (w449616 (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := w378662 ▸ ⟨b.1, rfl⟩
    change w560990 O.subtype (lift hO hB b) = _
    rw [w848544, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [w372111]
    rfl

end

section
open IsLocalRing w541206

omit [Algebra F K] in
theorem w251826 {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem w104579 {k L : Type} [Field k] [Field L] (basis : w705092.w541206.w589792)
    (ρ : k →+* L)
    {C : w569116 k g} (hC : C.v225906) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine w251826.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((w560990 ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : w560990 ρ y ∈ (C.map ρ).ring := w251826.1 h _
    (hy.map_of_comp_eq φ (w560990 ρ) (RingHom.ext fun _ => rfl))
    ⟨w560990 ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (w560990 ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((w560990 ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (w560990 ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing w541206
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (w801563 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem w221560 (h : w374000 g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra w713276
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => w713276 (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem v457525 (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply w988477 O.subtype Subtype.val_injective
  rw [w848544]
  change ι (algebraMap F (w801563 j) r.1) = _
  rw [ι.commutes, w705092.w541206.w752861, w705092.w541206.w752861]
  ext n
  rw [w910029]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem w867373 (before : w625153) (hι : Function.Injective ι) {D : w569116 O.toSubring g}
    (hD : D.v225906) (w378662 : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (w950761 hO hB before hD w378662 _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((w721285 hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((w721285 hO hB).map_mul a b)
      map_zero' := Subtype.ext ((w721285 hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((w721285 hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (v457525 hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (w560990 O.subtype) e'
    rw [w848544, w848544] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (w950761 hO hB before hD w378662 y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing w541206

set_option maxHeartbeats 800000 in
theorem w130658 [NumberField F] (before : w625153) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (w801563 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : w782387 F K g) (ht : ∃ t, (j t).order = 1) (h : w374000 g w ι μ)
    (w477261 : Submodule.span F (B : Set (w801563 j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    w738162.w060579 g (w550061 hO hB) ∧ IsIntegrallyClosed (w550061 hO hB) := by
  obtain ⟨D, hD, w378662⟩ := w973904 before hO hB hg hgen ht h w477261
  have hι := w221560 h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := w867373 hO hB before hι hD w378662
  have w942729 : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.w279647 g).2 O.toSubring D hD w942729
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have w283160 := before.cells.w930249.w814691 O.toSubring g D hD
  have w059037 := w283160.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have w159560 : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    w104579 before.cells.w930249.w814691
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) w059037.1 cot
  have w100742 := (before.cells.w930249.w811665 (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ w059037.1 rfl
  have eq : ((w550061 hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact w059037.2.2.2.1 (lift hO hB b) ((w950761 hO hB before hD w378662 _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (w950761 hO hB before hD w378662 (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change w560990 (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (w550061 hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (w550061 hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (w550061 hO hB).mul_mem hx hy
  have w412199 : w550061 hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [w412199]
  exact ⟨⟨w100742.1, w100742.2.1⟩, w159560⟩

end

end w665791

theorem w665791 : w662054 := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB w477261 w387345
  obtain ⟨⟨w630540, fin⟩, -⟩ := before.w132133 F K w O ∅ g hO
  obtain ⟨w658876, normal⟩ :=
    w665791.w130658 (w := w.1) before hO hB hg hgen ht h w477261
  exact w665791.w453535 (w := w.1) before single hO hB hg hgen ht h w477261 w658876 normal

end w439130.w285463
