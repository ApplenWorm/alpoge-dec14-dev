module
public import P.M00352
public import P.M52658

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416 w439130.v587466

section Lift

variable {M : ℕ}

def w188323 (t : w594081 g) : Derivation ℂ (w660187 g) (w660187 g) :=
  (w618649 (nonZeroDivisors (w722280 g)) (w520607 t)).choose

@[simp]
theorem w786819 (t : w594081 g) (F : w722280 g) :
    w188323 t (algebraMap (w722280 g) (w660187 g) F) =
      algebraMap (w722280 g) (w660187 g) (w520607 t F) :=
  (w618649 (nonZeroDivisors (w722280 g)) (w520607 t)).choose_spec F

theorem w023415 (F : w034115 g) :
    w837711 g F = algebraMap (w722280 g) (w660187 g) (w874333 g F) := rfl

theorem w306133 (j : Fin g) (F : w034115 g) : w895158 j (w837711 g F) = 0 := by
  rw [w023415, w831180, w230128, map_zero]

theorem w581197 (t : w594081 g) (F : w034115 g) :
    w188323 t (w837711 g F) =
      w837711 g (w999892.w459871 (w144373 g) (Pi.single t 1) F) := by
  rw [w023415, w786819, w476254]
  rfl

def w652560 (g : ℕ) : w660187 g := w837711 g (w969531 g)

def w198085 (g : ℕ) : w660187 g := algebraMap ℂ (w660187 g) (2 * Real.pi * I)

def w941724 (s : Multiset (Fin g)) (M : ℕ) (e : w935068 g M) : w660187 g :=
  w837711 g (w616038 s M e)

theorem w284426 (e : w935068 g M) :
    w837711 g (w252331 M e) = w652560 g * w941724 0 M e := by
  rw [w252331, map_mul]
  rfl

theorem w062646 : w652560 g ≠ 0 := by
  refine (map_ne_zero_iff (w837711 g) w116852).2 fun h => ?_
  obtain ⟨t, ht⟩ := w208607 (g := g)
  obtain ⟨x, -, hx⟩ := w959643 (τ := w708874 t) ht 1
  have h1 : w999892.v080867 x (w969531 g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def w899568 (s : Multiset (Fin g)) (M : ℕ) (e : w935068 g M) : w722280 g :=
  w147241 g * w061606 s M 1 e

def w525597 (s : Multiset (Fin g)) (M : ℕ) (e : w935068 g M) : w660187 g :=
  algebraMap (w722280 g) (w660187 g) (w899568 s M e)

theorem w378801 (e : w935068 g M) : w907575 M e = w525597 0 M e := rfl

theorem w619729 (e : w935068 g M) : w525597 0 M e ≠ 0 :=
  w558969 M e

theorem w770388 (j : Fin g) (s : Multiset (Fin g)) (e : w935068 g M) :
    w895158 j (w525597 s M e) = w525597 (j ::ₘ s) M e := by
  rw [w525597, w831180, w899568, Derivation.leibniz, w683806,
    w715357, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem w088778 (s : Multiset (Fin g)) (e : w935068 g M) :
    w188323 none (w525597 s M e) = 0 := by
  rw [w525597, w786819, w899568, Derivation.leibniz, w573118,
    w386716, smul_zero, smul_zero, add_zero, map_zero]

theorem w316774 (p : w574215 g) (s : Multiset (Fin g)) (e : w935068 g M) :
    w188323 (some p) (w525597 s M e) = w198085 g * w525597 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : w520607 (some p) (w899568 s M e) =
      algebraMap ℂ (w722280 g) (2 * Real.pi * I) * w899568 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [w899568, w899568, Derivation.leibniz, w573118,
      w465193, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [w525597, w786819, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem w505361 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : w999892 U}
    (h : ∀ x, w999892.v080867 x F = w999892.v080867 x G) : F = G :=
  Subtype.ext (funext h)

private theorem w238162 (s : Multiset (Fin g)) (e : w935068 g M) (x : w162124 g) :
    w999892.v080867 x (w899568 s M e) = x.1 (.inr none) *
      w970752 s M (w144437 fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem w139353 (s : Multiset (Fin g)) (e : w935068 g M) (x : w162124 g) :
    w999892.v080867 x (w874333 g (w616038 s M e)) =
      w970752 s M (w144437 fun t => x.1 (.inl t)) 0 e := by
  rw [← w265488]
  show w970752 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem w210565 (s : Multiset (Fin g)) (e : w935068 g M) (x : w144373 g) :
    w999892.v080867 x (w616038 s M e) = w970752 s M (w144437 x.1) 0 e := rfl

abbrev w314855 (g M : ℕ) := w935068 g M × w935068 g M × w935068 g M × w935068 g M

def w265675 (j k : Fin g) (a b : w935068 g M) : w660187 g :=
  w525597 {j, k} M a * w525597 0 M b + w525597 0 M a * w525597 {j, k} M b -
    w525597 {j} M a * w525597 {k} M b - w525597 {k} M a * w525597 {j} M b

theorem w118928 (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : w935068 g M}
    (h : w974279 a b c d) :
    ∃ l : w314855 g M → ℂ, (∀ x, l x ∈ w010622 M) ∧
      (2 : w660187 g) ^ g * w941724 0 M c * w941724 0 M d * (w525597 0 M a * w525597 0 M b) =
        ∑ x, algebraMap ℂ (w660187 g) (l x) * w525597 0 M x.1 * w525597 0 M x.2.1 *
          (w941724 0 M x.2.2.1 * w941724 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : w660187 g) ^ g * w941724 0 M c * w941724 0 M d * w265675 j k a b =
        ∑ x, algebraMap ℂ (w660187 g) (l x) * w525597 0 M x.1 * w525597 0 M x.2.1 *
          (w941724 {j, k} M x.2.2.1 * w941724 0 M x.2.2.2 + w941724 0 M x.2.2.1 * w941724 {j, k} M x.2.2.2 +
            w941724 {j} M x.2.2.1 * w941724 {k} M x.2.2.2 + w941724 {k} M x.2.2.1 * w941724 {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := w322053 hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : w722280 g) ^ g * w874333 g (w616038 0 M c) * w874333 g (w616038 0 M d) *
        (w899568 0 M a * w899568 0 M b) =
        ∑ x, algebraMap ℂ (w722280 g) (l x) * w899568 0 M x.1 * w899568 0 M x.2.1 *
          (w874333 g (w616038 0 M x.2.2.1) * w874333 g (w616038 0 M x.2.2.2)) := by
      refine w505361 fun x => ?_
      have hx : w137641 (w144437 fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, w238162,
        w139353]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (w722280 g) (w660187 g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : w722280 g) ^ g * w874333 g (w616038 0 M c) * w874333 g (w616038 0 M d) *
        (w899568 {j, k} M a * w899568 0 M b + w899568 0 M a * w899568 {j, k} M b -
          w899568 {j} M a * w899568 {k} M b - w899568 {k} M a * w899568 {j} M b) =
        ∑ x, algebraMap ℂ (w722280 g) (l x) * w899568 0 M x.1 * w899568 0 M x.2.1 *
          (w874333 g (w616038 {j, k} M x.2.2.1) * w874333 g (w616038 0 M x.2.2.2) +
            w874333 g (w616038 0 M x.2.2.1) * w874333 g (w616038 {j, k} M x.2.2.2) +
            w874333 g (w616038 {j} M x.2.2.1) * w874333 g (w616038 {k} M x.2.2.2) +
            w874333 g (w616038 {k} M x.2.2.1) * w874333 g (w616038 {j} M x.2.2.2)) := by
      refine w505361 fun x => ?_
      have hx : w137641 (w144437 fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        w238162, w139353]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (w722280 g) (w660187 g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem w676044 (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : w935068 g M}
    (h : w974279 a b c d) :
    ∃ l : w314855 g M → ℂ, (∀ x, l x ∈ w010622 M) ∧
      ∑ x, algebraMap ℂ (w660187 g) (l x) * w941724 0 M x.1 * w941724 0 M x.2.1 * w941724 0 M x.2.2.1 *
        w941724 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : w660187 g) ^ g * w941724 0 M c * w941724 0 M d *
          (w941724 {j} M a * w941724 {k} M b + w941724 {k} M a * w941724 {j} M b) =
        ∑ x, algebraMap ℂ (w660187 g) (l x) * w941724 0 M x.1 * w941724 0 M x.2.1 * w941724 0 M x.2.2.1 *
          w941724 {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := w050807 hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (w034115 g) (l x) * w616038 0 M x.1 * w616038 0 M x.2.1 *
        w616038 0 M x.2.2.1 * w616038 0 M x.2.2.2 = 0 := by
      refine w505361 fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, w210565]
      exact (H _ x.2).1
    have := congrArg (w837711 g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : w034115 g) ^ g * w616038 0 M c * w616038 0 M d *
        (w616038 {j} M a * w616038 {k} M b + w616038 {k} M a * w616038 {j} M b) =
        ∑ x, algebraMap ℂ (w034115 g) (l x) * w616038 0 M x.1 * w616038 0 M x.2.1 *
          w616038 0 M x.2.2.1 * w616038 {j, k} M x.2.2.2 := by
      refine w505361 fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        w210565]
      exact (H _ x.2).2 j k
    have := congrArg (w837711 g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def w053052 (M : ℕ) (e : w935068 g M) (t : w594081 g) : w660187 g :=
  w837711 g (w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M e))

@[simp]
theorem w075538 (e : w935068 g M) : w053052 M e none = w941724 0 M e := by
  rw [w053052, w252331, Derivation.leibniz, w257698, w671088, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem w596510 (e : w935068 g M) (p : w574215 g) :
    w053052 M e (some p) = w198085 g * w652560 g * w941724 {p.1.1, p.1.2} M e := by
  rw [w053052, w252331, Derivation.leibniz, w257698, w360144,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [w198085, w652560, w941724]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def w969523 (M : ℕ) (a b : w935068 g M) (t : w594081 g) : w660187 g :=
  t.elim (2 * w525597 0 M a * w525597 0 M b) fun p =>
    w198085 g * w652560 g * w265675 p.1.1 p.1.2 a b

def w622018 (M : ℕ) (a b : w935068 g M) (t : w594081 g) : w660187 g :=
  t.elim 0 fun p => w198085 g * w652560 g *
    (w941724 {p.1.1} M a * w941724 {p.1.2} M b + w941724 {p.1.2} M a * w941724 {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (w660187 g)]

variable (B M) in
def w687108 : Submodule B (w594081 g → w660187 g) := Submodule.span B (Set.range (w053052 M))

variable (B M) in
def w246261 : Submodule B (w594081 g → w660187 g) :=
  Submodule.span B {v | ∃ a b : w935068 g M, ∃ w ∈ w687108 M B,
    v = (w525597 0 M a * w525597 0 M b) • w}

theorem w923426 {r e a b : w935068 g M} (ha : w319653 a r) (hb : w319653 b e) :
    w974279 r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem w613031.w933770 {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : w613031 g M c B) {N : Submodule B V} {v : V} (r e : w935068 g M)
    (h : ∀ a b, w319653 a r → w319653 b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : w935068 g M) (w : V), (∀ a, w319653 a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | w319653 a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.w741979 s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.w217001.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem w613031.w502356 {c : ℕ} (T : w613031 g M c B) (a : w935068 g M) :
    algebraMap B (w660187 g) (T.null a) = w652560 g * w941724 0 M a := by
  rw [T.w332612, w284426]

theorem w613031.w312469 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : w613031 g M c B)
    (r e : w935068 g M) : w652560 g • w622018 M r e ∈ w687108 M B := by
  refine T.w933770 r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := w676044 hM h2 (w923426 ha hb)
  choose β hβ using fun x => T.w785329 hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (w652560 g • w622018 M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • w053052 M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.w502356, hβ]
    cases t with
    | none =>
      have := congrArg (w652560 g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [w622018, Option.elim_none, mul_zero, w075538]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (w652560 g ^ 4 * w198085 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [w622018, Option.elim_some, w596510]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem w613031.w764356 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : w613031 g M c B)
    (a b : w935068 g M) : (w652560 g)⁻¹ • w969523 M a b ∈ w246261 M B := by
  refine T.w933770 a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := w118928 hM h2 (w923426 hc₁ hc₂)
  choose β hβ using fun x => T.w785329 hM (hl x)
  have hκ := w062646 (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((w652560 g)⁻¹ • w969523 M a b) =
      ∑ x, β x • ((w525597 0 M x.1 * w525597 0 M x.2.1) • (T.null x.2.2.1 • w053052 M x.2.2.2 +
        T.null x.2.2.2 • w053052 M x.2.2.1 + w652560 g • w622018 M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.w502356, hβ]
    cases t with
    | none =>
      have := congrArg (2 * w652560 g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [w969523, w622018, Option.elim_none, mul_zero, add_zero, w075538]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (w652560 g ^ 2 * w198085 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [w969523, w622018, Option.elim_some, w596510]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.w312469 hM h2 _ _)

end Lift

end w439130.w611278
