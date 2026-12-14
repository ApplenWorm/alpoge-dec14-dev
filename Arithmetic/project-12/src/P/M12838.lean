module

public import P.M38282
public import P.M41288

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w260052

open Module Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w744220 (𝓑 : v354052 k K) : LinearIndependent k⟮𝓑.t⟯ 𝓑.dual := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun x => Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω i * x)) hg
  simpa [Finset.mul_sum, mul_smul_comm, 𝓑.w075722] using h

def v355417 (𝓑 : v354052 k K) : Basis (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ K :=
  haveI : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  basisOfLinearIndependentOfCardEqFinrank (w744220 𝓑) (by rw [finrank_eq_card_basis 𝓑.ω])

theorem w224328 (𝓑 : v354052 k K) (s : K) :
    ∑ l, Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) • 𝓑.dual l = s := by
  have hb : ∀ l, v355417 𝓑 l = 𝓑.dual l := fun l => by simp [v355417]
  have h : ∀ l, Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) = (v355417 𝓑).repr s l := by
    intro l
    conv_lhs => rw [← (v355417 𝓑).sum_repr s]
    simp [hb, Finset.sum_mul, mul_comm (𝓑.dual _) (𝓑.ω l), 𝓑.w075722]
  simp_rw [h, ← hb]
  exact (v355417 𝓑).sum_repr s

theorem w302143 (R : Subalgebra k K) {n : ℕ} (f : Fin (n + 1) → K) (h0 : f 0 = 1)
    (hmul : ∀ i j, f i * f j ∈ Submodule.span R (Set.range f)) (l : Fin (n + 1)) : IsIntegral R (f l) := by
  let M : Submodule R K := Submodule.span R (Set.range f)
  have hM : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    have : M * M ≤ M := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact hmul i j
    exact this (Submodule.mul_mem_mul hx hy)
  have h1 : (1 : K) ∈ M := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (M.toSubalgebra h1 hM) (by simpa using Submodule.fg_span (Set.finite_range f))
    _ (Submodule.subset_span ⟨l, rfl⟩)

theorem w836458 (𝓑 : v354052 k K) (l : Fin (𝓑.m + 1)) : IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l) := by
  refine w302143 _ 𝓑.ω 𝓑.w692732 (fun i j => ?_) l
  rw [𝓑.mul_eq]
  refine Submodule.sum_mem _ fun a _ => ?_
  have : aeval 𝓑.t (𝓑.table i j a) * 𝓑.ω a =
      (⟨_, aeval_mem_adjoin_singleton k 𝓑.t⟩ : Algebra.adjoin k {𝓑.t}) • 𝓑.ω a := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem w566595 {t : K} (ht : t ≠ 0) {p : k[X]} {e n : ℕ} (h : p.natDegree + e ≤ n) :
    aeval t p * t ^ e / t ^ n ∈ Algebra.adjoin k {t⁻¹} := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_div]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show i + e ≤ n by have := Finset.mem_range.1 hi; omega)
  have : p.coeff i • t ^ i * t ^ e / t ^ (i + e + c) = algebraMap k K (p.coeff i) * t⁻¹ ^ c := by
    rw [Algebra.smul_def, inv_pow]
    field_simp
    ring
  rw [this]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) _)

theorem w977733 (𝓑 : v354052 k K) (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  have ht : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  refine w302143 _ (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) (by simp [𝓑.w692732, 𝓑.d_zero])
    (fun i j => ?_) l
  have : 𝓑.ω i / 𝓑.t ^ 𝓑.d i * (𝓑.ω j / 𝓑.t ^ 𝓑.d j) = ∑ a, (aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a /
      𝓑.t ^ (𝓑.d i + 𝓑.d j)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
    rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
    ring
  rw [this]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hc : aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a / 𝓑.t ^ (𝓑.d i + 𝓑.d j) ∈ Algebra.adjoin k {𝓑.t⁻¹} := by
    by_cases h0 : 𝓑.table i j a = 0
    · simp [h0]
    · exact w566595 ht (𝓑.w495396 i j a h0)
  have : (aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a / 𝓑.t ^ (𝓑.d i + 𝓑.d j)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      (⟨_, hc⟩ : Algebra.adjoin k {𝓑.t⁻¹}) • (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem w602442 {t : K} (ht : Transcendental k t) {p q : k[X]} {d : ℕ}
    (h : aeval t⁻¹ q = t ^ 2 / t ^ d * aeval t p) (hp : p ≠ 0) : p.natDegree + 2 ≤ d := by
  have w846707 : t ≠ 0 := ht.ne_zero
  let _ : Invertible t := invertibleOfNonzero w846707
  set N := q.natDegree
  have hle : (reflect N q).natDegree ≤ N := le_of_le_of_eq natDegree_reflect_le (max_self _)
  have h1 : aeval t (reflect N q) = aeval t⁻¹ q * t ^ N := by
    have := eval₂_reflect_mul_pow (algebraMap k K) t N (reflect N q) hle
    rw [reflect_reflect, invOf_eq_inv] at this
    simpa [aeval_def] using this.symm
  have h2 : aeval t (X ^ d * reflect N q - X ^ (N + 2) * p) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, h1, h]
    field_simp
    ring
  have h3 := sub_eq_zero.1 ((transcendental_iff.1 ht) _ h2)
  have hq : reflect N q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact hp (by simpa using (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ X_ne_zero))
  have := congrArg natDegree h3
  rw [natDegree_X_pow_mul _ hq, natDegree_X_pow_mul _ hp] at this
  omega


theorem w341737 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))

theorem w211969 {E F : IntermediateField k K} (h : E = F) (x : K) :
    (Algebra.trace E K x : K) = Algebra.trace F K x := by
  subst h
  rfl

theorem w090937 {t : K} (ht : t ≠ 0) (s : K) :
    (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ = s • KaehlerDifferential.D k K t := by
  rw [Derivation.leibniz_inv, smul_smul]
  congr 1
  field_simp

theorem w238397 {t s : K} (h : v024771 k t s) (O : ValuationSubring K)
    (hO : ∀ c : k, algebraMap k K c ∈ O) : s • KaehlerDifferential.D k K t ∈
      Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u} := by
  have h' := h
  unfold v024771 w097822 at h'
  exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h' O) hO

theorem w115234 [CharZero k] (hD : w187995) (𝓑 : v354052 k K) {s : K} (hs : v024771 k 𝓑.t s)
    (l : Fin (𝓑.m + 1)) : ∃ p : k[X], (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) = aeval 𝓑.t p ∧
      (p = 0 ∨ p.natDegree + 2 ≤ 𝓑.d l) := by
  have w846707 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have heq := w341737 (k := k) 𝓑.t
  have w539228 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := heq ▸ hfin
  have w046262 : Transcendental k 𝓑.t⁻¹ := fun h => 𝓑.transcendental (by simpa using h.inv)
  have h1 := (hD k K 𝓑.t s 𝓑.transcendental hfin).1 (fun O hO _ => w238397 hs O hO)
  have h2 := (hD k K 𝓑.t⁻¹ (-(𝓑.t ^ 2 * s)) w046262 w539228).1
    (fun O hO _ => by rw [w090937 w846707]; exact w238397 hs O hO)
  obtain ⟨p, hp⟩ : ∃ p : k[X], aeval 𝓑.t p = (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) := by
    have := h1 (𝓑.ω l) (w836458 𝓑 l)
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at this
  refine ⟨p, hp.symm, ?_⟩
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  refine Or.inr ?_
  have h3 := h2 (𝓑.ω l / 𝓑.t ^ 𝓑.d l) (w977733 𝓑 l)
  rw [w211969 heq] at h3
  set g := AdjoinSimple.gen k 𝓑.t
  have hc : -(𝓑.t ^ 2 * s) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = (-g ^ 2 / g ^ 𝓑.d l) • (s * 𝓑.ω l) := by
    rw [Algebra.smul_def]
    simp only [g, map_div₀, map_neg, map_pow, AdjoinSimple.algebraMap_gen]
    field_simp
  rw [hc, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hp] at h3
  have h4 := Subalgebra.neg_mem _ h3
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h4
  obtain ⟨q, hq⟩ := h4
  refine w602442 𝓑.transcendental (q := q) ?_ hp0
  have hq' : aeval 𝓑.t⁻¹ q = _ := hq
  rw [hq']
  simp [g]
  ring


theorem v361618 [CharZero k] (hD : w187995) (𝓑 : v354052 k K) {s : K} (hs : v024771 k 𝓑.t s) :
    s ∈ Submodule.span k (Set.range 𝓑.s) := by
  rw [← w224328 𝓑 s]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨p, hp, w795580⟩ := w115234 hD 𝓑 hs l
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hp]
  rcases w795580 with rfl | w795580
  · simp
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i < 𝓑.d l - 1 := by have := Finset.mem_range.1 hi; omega
  have : p.coeff i • 𝓑.t ^ i * 𝓑.dual l = p.coeff i • 𝓑.s ⟨l, ⟨i, hi'⟩⟩ := by
    simp [v354052.s]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem w231233 {t : K} (ht : Transcendental k t) :
    LinearIndependent k fun j : ℕ => AdjoinSimple.gen k t ^ j := by
  refine LinearIndependent.of_comp (k⟮t⟯.val.toLinearMap) ?_
  have h := (linearIndependent_powers_iff_aeval (Algebra.lmul k K t) 1).2 fun p hp => by
    rw [aeval_algHom_apply] at hp
    exact transcendental_iff.1 ht p (by simpa using hp)
  have he : ∀ n : ℕ, (Algebra.lmul k K t ^ n) 1 = t ^ n := fun n => by
    rw [← map_pow]
    simp
  simp only [he] at h
  convert h using 1
  funext j
  simp


theorem w109827 (𝓑 : v354052 k K) : LinearIndependent k 𝓑.s := by
  have h : LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.dual p.2 :=
    linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
      (w231233 𝓑.transcendental) (w744220 𝓑)
  let e : 𝓑.v185394 → ℕ × Fin (𝓑.m + 1) := fun a => ((a.2 : ℕ), a.1)
  have hinj : Function.Injective e := by
    rintro ⟨l, j⟩ ⟨l', j'⟩ hab
    obtain ⟨hj, hl⟩ := Prod.mk.inj hab
    dsimp only at hj hl
    subst hl
    rw [Fin.ext hj]
  have hs : 𝓑.s = (fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.dual p.2) ∘ e := by
    funext a
    simp [e, v354052.s, Algebra.smul_def]
  rw [hs]
  exact h.comp e hinj

theorem w375223 [CharZero k] (𝓑 : v354052 k K) :
    Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  refine ⟨fun s s' h => ?_, fun w => ?_⟩
  · have := congrArg 𝓑.D.liftKaehlerDifferential h
    simpa [Derivation.liftKaehlerDifferential_comp_D, 𝓑.w308399] using this
  · obtain ⟨b, hb⟩ := w439130.w843312.w330185.v059528
      (w439130.w843312.w867230.w718093 𝓑.t 𝓑.transcendental hfin) 𝓑.t 𝓑.transcendental
    refine ⟨b.repr w (), ?_⟩
    simp only
    rw [← hb]
    conv_rhs => rw [← b.sum_repr w]
    simp

end w260052

open Module w260052 in
theorem w836144 : w260052 := by
  intro hD k K _ _ _ _ 𝓑
  have hbij := w375223 𝓑
  let φ : K →ₗ[k] Ω[K⁄k] := (LinearMap.toSpanSingleton K Ω[K⁄k] (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : w097822 k K ≤ (Submodule.span k (Set.range 𝓑.s)).map φ := by
    intro w hw
    obtain ⟨s, rfl⟩ := hbij.2 w
    exact ⟨s, v361618 hD 𝓑 hw, rfl⟩
  have : FiniteDimensional k (Submodule.span k (Set.range 𝓑.s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  refine ⟨w109827 𝓑, fun s hs => v361618 hD 𝓑 hs, ?_, fun w387345 => ?_, hbij⟩
  · calc w236986 k K = finrank k (w097822 k K) := rfl
      _ ≤ finrank k ((Submodule.span k (Set.range 𝓑.s)).map φ) := Submodule.finrank_mono hle
      _ ≤ finrank k (Submodule.span k (Set.range 𝓑.s)) := Submodule.finrank_map_le φ _
      _ ≤ Fintype.card 𝓑.v185394 := finrank_range_le_card _
  · have heq : w097822 k K = (Submodule.span k (Set.range 𝓑.s)).map φ := by
      refine le_antisymm hle ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact w387345 a
    rw [w236986, heq, ← (Submodule.equivMapOfInjective φ hbij.1 _).finrank_eq,
      finrank_span_eq_card (w109827 𝓑)]
end w387988.w897473
