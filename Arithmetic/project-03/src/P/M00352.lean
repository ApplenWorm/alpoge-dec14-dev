module
public import P.M81914
public import P.M00652
public import P.M58367

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416 w439130.v587466

private theorem w955365 (F : w034115 g) :
    w837711 g F = algebraMap (w722280 g) (w660187 g) (w874333 g F) := rfl

theorem w601364 (j : Fin g) (x : FractionRing (w034115 g)) :
    w895158 j (w415910 g x) = 0 := by
  have hb : ∀ F : w034115 g,
      w895158 j (w415910 g (algebraMap (w034115 g) (FractionRing (w034115 g)) F)) = 0 := by
    intro F
    rw [w415910, IsFractionRing.lift_algebraMap]
    change w895158 j (w837711 g F) = 0
    rw [w955365, w831180, w230128, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := w034115 g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem w491495 {M : ℕ} (hM : 0 < M) : w794249 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [w794249, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem w613031.w785329 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M)
    (T : w613031 g M c B) {x : ℂ} (hx : x ∈ w010622 M) :
    ∃ b : B, algebraMap B (w660187 g) b = algebraMap ℂ (w660187 g) x := by
  rw [w010622] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.w023219, ← map_pow, w491495 hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (w660187 g)).map_add, (algebraMap ℂ (w660187 g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (w660187 g)).map_mul, (algebraMap ℂ (w660187 g)).map_mul, hb, hb']⟩

private abbrev w483981 (g M : ℕ) :=
  w935068 g M × w935068 g M × w935068 g M × w935068 g M

private theorem w894062 {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem w027596 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : w935068 g M) :
    ∃ s : w935068 g M, ∀ d, w319653 d s → w974279 a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have w860464 : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem w613031.w849231 {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (w660187 g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : w613031 g M c₀ B) {S : Submodule B V}
    {v : V} (a b : w935068 g M) (n : ℕ)
    (h : ∀ c d, w974279 a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine w894062 (T.w741979 a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := w027596 hM h2 a b c
  refine w894062 (T.w741979 s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.w217001.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem w613031.w831180 {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (w660187 g)] (T : w613031 g M c B) (j : Fin g) (b : B) :
    w895158 j (algebraMap B (w660187 g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, w601364]

private def w613031.w459871 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (T : w613031 g M c B) (j : Fin g) : Derivation B (w660187 g) (w660187 g) :=
  Derivation.mk'
    { toFun := w895158 j
      map_add' := (w895158 j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.w831180,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (w895158 j).leibniz f f'

private theorem w613031.w204094 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (T : w613031 g M c B) (j : Fin g) (f : w660187 g) : T.w459871 j f = w895158 j f := rfl

private theorem w308130 (M : ℕ) (j : Fin g) (a : w935068 g M) :
    w895158 j (algebraMap (w722280 g) (w660187 g) (w456002 M a)) =
      algebraMap (w722280 g) (w660187 g) (w147241 g * w061606 {j} M 1 a) := by
  rw [w831180, w456002, Derivation.leibniz,
    w683806, w715357, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def w398966 (M : ℕ) (b : w935068 g M) : w660187 g :=
  algebraMap (w722280 g) (w660187 g) (w147241 g ^ 4 * w061606 0 M 2 b)

private theorem w330409 {f f' : w722280 g} (h : ∀ x, w999892.v080867 x f = w999892.v080867 x f') :
    f = f' := Subtype.ext (funext h)

private theorem w597631 (x : w162124 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : w935068 g M) : w999892.v080867 x (w061606 s M r c) =
      w970752 s M (w144437 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem w879135 (x : w162124 g) : w999892.v080867 x (w147241 g) = x.1 (.inr none) := rfl

private theorem w034977 (x : w162124 g) :
    w999892.v080867 x (w874333 g (w969531 g)) = x.1 (.inl none) := rfl

private theorem w139353 (x : w162124 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : w935068 g M) : w999892.v080867 x (w874333 g (w616038 s M c)) =
      w970752 s M (w144437 fun t => x.1 (.inl t)) 0 c := rfl

private theorem w047337 {M : ℕ} {a b c d : w935068 g M} (l : w483981 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * w970752 0 M τ 0 c * w970752 0 M τ 0 d *
          (w970752 0 M τ z b * w970752 {j} M τ z a - w970752 0 M τ z a * w970752 {j} M τ z b) =
        ∑ x : w483981 g M, l x * w970752 0 M τ z x.1 * w970752 0 M τ z x.2.1 *
          w970752 0 M τ 0 x.2.2.1 * w970752 {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
        (w907575 M b * w895158 j (w907575 M a) -
          w907575 M a * w895158 j (w907575 M b)) =
      ∑ x : w483981 g M, algebraMap ℂ (w660187 g) (l x) * w907575 M x.1 * w907575 M x.2.1 *
        w837711 g (w252331 M x.2.2.1) * w024281 M x.2.2.2 j := by
  have hA :
      (2 : w722280 g) ^ g * w874333 g (w252331 M c) * w874333 g (w252331 M d) *
          (w456002 M b * (w147241 g * w061606 {j} M 1 a) -
            w456002 M a * (w147241 g * w061606 {j} M 1 b)) =
        ∑ x : w483981 g M, algebraMap ℂ (w722280 g) (l x) * w456002 M x.1 * w456002 M x.2.1 *
          w874333 g (w252331 M x.2.2.1) * w874333 g (w969531 g * w616038 {j} M x.2.2.2) := by
    refine w330409 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      w456002, w252331, w597631, w879135, w034977,
      w139353, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (w722280 g) (w660187 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (w722280 g) (w660187 g)] at h
  simp only [w907575, w308130, w024281, w955365, map_mul]
  linear_combination h

private theorem w658746 {M : ℕ} {e b c d : w935068 g M} (l : w483981 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * w970752 {j} M τ 0 e * w970752 0 M τ ((2 : ℂ) • z) b *
          w970752 0 M τ 0 c * w970752 0 M τ 0 d =
        ∑ x : w483981 g M, l x * w970752 0 M τ z x.1 * w970752 0 M τ z x.2.1 *
          (w970752 0 M τ z x.2.2.2 * w970752 {j} M τ z x.2.2.1 -
            w970752 0 M τ z x.2.2.1 * w970752 {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : w660187 g) ^ (g + 1) * w024281 M e j * w398966 M b * w837711 g (w252331 M c) *
        w837711 g (w252331 M d) =
      w837711 g (w969531 g) ^ 3 * ∑ x : w483981 g M, algebraMap ℂ (w660187 g) (l x) *
        w907575 M x.1 * w907575 M x.2.1 *
        (w907575 M x.2.2.2 * w895158 j (w907575 M x.2.2.1) -
          w907575 M x.2.2.1 * w895158 j (w907575 M x.2.2.2)) := by
  have hA :
      (2 : w722280 g) ^ (g + 1) * w874333 g (w969531 g * w616038 {j} M e) *
          (w147241 g ^ 4 * w061606 0 M 2 b) * w874333 g (w252331 M c) *
          w874333 g (w252331 M d) =
        w874333 g (w969531 g) ^ 3 * ∑ x : w483981 g M, algebraMap ℂ (w722280 g) (l x) *
          w456002 M x.1 * w456002 M x.2.1 *
          (w456002 M x.2.2.2 * (w147241 g * w061606 {j} M 1 x.2.2.1) -
            w456002 M x.2.2.1 * (w147241 g * w061606 {j} M 1 x.2.2.2)) := by
    refine w330409 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      w456002, w252331, w597631, w879135, w034977,
      w139353, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (w722280 g) (w660187 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (w722280 g) (w660187 g)] at h
  simp only [w907575, w308130, w024281, w398966, w955365,
    map_mul, map_pow]
  linear_combination h

private theorem w003975 {M : ℕ} {c : w935068 g M} (l : w483981 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * w970752 0 M τ z c ^ 4 =
        ∑ x : w483981 g M, l x * w970752 0 M τ ((2 : ℂ) • z) x.1 * w970752 0 M τ 0 x.2.1 *
          w970752 0 M τ 0 x.2.2.1 * w970752 0 M τ 0 x.2.2.2) :
    w837711 g (w969531 g) ^ 3 * ((2 : w660187 g) ^ g * w907575 M c ^ 4) =
      ∑ x : w483981 g M, algebraMap ℂ (w660187 g) (l x) * w398966 M x.1 * w837711 g (w252331 M x.2.1) *
        w837711 g (w252331 M x.2.2.1) * w837711 g (w252331 M x.2.2.2) := by
  have hA :
      w874333 g (w969531 g) ^ 3 * ((2 : w722280 g) ^ g * w456002 M c ^ 4) =
        ∑ x : w483981 g M, algebraMap ℂ (w722280 g) (l x) * (w147241 g ^ 4 * w061606 0 M 2 x.1) *
          w874333 g (w252331 M x.2.1) * w874333 g (w252331 M x.2.2.1) *
          w874333 g (w252331 M x.2.2.2) := by
    refine w330409 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      w456002, w252331, w597631, w879135, w034977,
      w139353, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (w722280 g) (w660187 g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (w722280 g) (w660187 g)] at h
  simp only [w907575, w398966, w955365, map_mul, map_pow]
  linear_combination h

private theorem w745682 : w837711 g (w969531 g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := w208607 (g := g)
  exact one_ne_zero (congrArg (fun f : w034115 g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (w116852 (h.trans (w837711 g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem w613031.w334554 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : w613031 g M c B) (a b : w935068 g M) :
    (fun j : Fin g => w907575 M b * T.w459871 j (w907575 M a) -
      w907575 M a * T.w459871 j (w907575 M b)) ∈
        Submodule.span B {v : Fin g → w660187 g | ∃ w ∈ w189907 B (w907575 (g := g) M) 2, ∃ e,
          v = w • w024281 M e} := by
  refine T.w849231 hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := w003925 hM h2 hcd
  choose β hβ using fun x => T.w785329 hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => w907575 M b *
      T.w459871 j (w907575 M a) - w907575 M a * T.w459871 j (w907575 M b)) =
      ∑ x : w483981 g M, (β x * T.null x.2.2.1) •
        ((w907575 M x.1 * w907575 M x.2.1) • w024281 M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.w332612, hβ, w613031.w204094]
    exact (w047337 l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, w816535 (w526642 _ x.1) (w526642 _ x.2.1), x.2.2.2, rfl⟩)

private theorem w613031.w926992 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : w613031 g M c B) (b e : w935068 g M) :
    (w398966 M b / w837711 g (w969531 g) ^ 3) • w024281 M e ∈
      Submodule.span B {v : Fin g → w660187 g | ∃ w ∈ w189907 B (w907575 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        w907575 M b * T.w459871 j (w907575 M a) -
          w907575 M a * T.w459871 j (w907575 M b)} := by
  refine T.w849231 hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := w574371 hM h2 hcd
  choose β hβ using fun x => T.w785329 hM (hl x)
  have hκ := pow_ne_zero 3 (w745682 (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((w398966 M b / w837711 g (w969531 g) ^ 3) • w024281 M e) =
      ∑ x : w483981 g M, β x • ((w907575 M x.1 * w907575 M x.2.1) • fun j =>
        w907575 M x.2.2.2 * T.w459871 j (w907575 M x.2.2.1) -
          w907575 M x.2.2.1 * T.w459871 j (w907575 M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.w332612, hβ, w613031.w204094]
    calc _ = (2 : w660187 g) ^ (g + 1) * w024281 M e j * w398966 M b *
          w837711 g (w252331 M c₁) * w837711 g (w252331 M d) / w837711 g (w969531 g) ^ 3 := by
          ring
      _ = w837711 g (w969531 g) ^ 3 * (∑ x : w483981 g M, algebraMap ℂ (w660187 g) (l x) *
          w907575 M x.1 * w907575 M x.2.1 *
          (w907575 M x.2.2.2 * w895158 j (w907575 M x.2.2.1) -
            w907575 M x.2.2.1 * w895158 j (w907575 M x.2.2.2))) /
            w837711 g (w969531 g) ^ 3 := by rw [w658746 l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, w816535 (w526642 _ x.1) (w526642 _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem w613031.w093762 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : w613031 g M c B) (c₁ e : w935068 g M) :
    w907575 M c₁ ^ 4 • w024281 M e ∈
      Submodule.span B {v : Fin g → w660187 g | ∃ w ∈ w189907 B (w907575 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        w907575 M b * T.w459871 j (w907575 M a) -
          w907575 M a * T.w459871 j (w907575 M b)} := by
  obtain ⟨l, hl, hrel⟩ := w937697 hM h2 c₁
  choose β hβ using fun x => T.w785329 hM (hl x)
  have hκ := pow_ne_zero 3 (w745682 (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.w217001.pow g)]
  have key : (2 : B) ^ g • (w907575 M c₁ ^ 4 • w024281 M e) =
      ∑ x : w483981 g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((w398966 M x.1 / w837711 g (w969531 g) ^ 3) • w024281 M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.w332612, hβ]
    calc _ = w837711 g (w969531 g) ^ 3 * ((2 : w660187 g) ^ g * w907575 M c₁ ^ 4) /
          w837711 g (w969531 g) ^ 3 * w024281 M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [w003975 l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.w926992 hM h2 x.1 e)

private theorem w613031.w620597 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (T : w613031 g M c B) (E : Fin g → w935068 g M) :
    algebraMap B (w660187 g) (T.minor E) =
      w375369 g c * (Matrix.of fun i j => w024281 M (E i) j).det := by
  have hm : (Matrix.of fun i j => w024281 M (E i) j) =
      (w837711 g).mapMatrix (w969531 g • Matrix.of fun i j => w616038 {j} M (E i)) := by
    ext i j
    rfl
  rw [T.w171474, w375369, w829896, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem w613031.w917917 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : w613031 g M c B) : ∃ P : w126505 B (w935068 g M) g (w907575 M),
      (∀ j f, P.deriv j f = w895158 j f) ∧ P.w526046 = w024281 M ∧
        P.volume = w375369 g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.w459871
     w526046 := w024281 M
     volume := w375369 g c
     minor := T.minor
     w171474 := T.w620597
     w161953 := T.w161953
     wronskian := T.w334554 hM h2
     gradient := T.w093762 hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end w439130.w611278
