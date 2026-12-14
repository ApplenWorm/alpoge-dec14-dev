import P.M33801
import P.M07877
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open NumberField Height Module E291425 ENNReal
noncomputable section

section
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F']

def w150149 (w : FinitePlace F) : ℕ := sInf {n : ℕ | 0 < n ∧ w (n : F) < 1}
def v663616 (w : FinitePlace F) : ℝ := -Real.log (w (w150149 w : F))
theorem w595309 (w : FinitePlace F) (n : ℕ) :
    w (n : F) < 1 ↔ ((n : 𝓞 F) ∈ w.maximalIdeal.asIdeal) := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply, ← FinitePlace.norm_lt_one_iff_mem F]
  simp

theorem w695246 (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ w150149 w ∣ n := by
  set P := w.maximalIdeal.asIdeal
  have w713276 : {n : ℕ | 0 < n ∧ w (n : F) < 1}.Nonempty :=
    ⟨Ideal.absNorm P, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.maximalIdeal.ne_bot),
      (w595309 w _).2 (Ideal.absNorm_mem P)⟩
  have hmem : 0 < w150149 w ∧ w (w150149 w : F) < 1 := Nat.sInf_mem w713276
  have hP : ((w150149 w : ℕ) : 𝓞 F) ∈ P := (w595309 w _).1 hmem.2
  constructor
  · intro hn
    have hr : ((n % w150149 w : ℕ) : 𝓞 F) ∈ P := by
      have h : ((n % w150149 w : ℕ) : 𝓞 F) = (n : 𝓞 F) - (w150149 w : 𝓞 F) * ((n / w150149 w : ℕ) : 𝓞 F) := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
      rw [h]
      exact P.sub_mem hn (P.mul_mem_right _ hP)
    by_contra hd
    have hpos : 0 < n % w150149 w := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hle : w150149 w ≤ n % w150149 w :=
      Nat.sInf_le (show n % w150149 w ∈ {n : ℕ | 0 < n ∧ w (n : F) < 1} from
        ⟨hpos, (w595309 w _).2 hr⟩)
    exact absurd (Nat.mod_lt n hmem.1) (not_lt.2 hle)
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul]
    exact P.mul_mem_right _ hP

theorem w767443 (w : FinitePlace F) : (w150149 w).Prime ∧ ∀ n : ℕ, w (n : F) < 1 ↔ w150149 w ∣ n := by
  have hiff := w695246 w
  refine ⟨Nat.prime_iff.2 ⟨?_, ?_, ?_⟩,
    fun n => (w595309 w n).trans (hiff n)⟩
  · intro h
    have hd := (hiff _).1 (Ideal.absNorm_mem w.maximalIdeal.asIdeal)
    rw [h, zero_dvd_iff, Ideal.absNorm_eq_zero_iff] at hd
    exact w.maximalIdeal.ne_bot hd
  · rw [Nat.isUnit_iff]
    intro h
    have h1 := (hiff 1).2 (h ▸ dvd_refl _)
    rw [Nat.cast_one, ← Ideal.eq_top_iff_one] at h1
    exact w.maximalIdeal.isPrime.ne_top h1
  · intro a b hab
    rw [← hiff, Nat.cast_mul] at hab
    rw [← hiff, ← hiff]
    exact w.maximalIdeal.isPrime.mem_or_mem hab
theorem w291232 (w : FinitePlace F) : w150149 w ∣ Ideal.absNorm w.maximalIdeal.asIdeal := by
  refine ((w767443 w).2 _).1 ?_
  have h := (FinitePlace.norm_lt_one_iff_mem (K := F) (v := w.maximalIdeal)
    (Ideal.absNorm w.maximalIdeal.asIdeal : 𝓞 F)).2 (Ideal.absNorm_mem _)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h
theorem w261742 (w : FinitePlace F) : Real.log (w225675 w) ≤ v663616 w ∧ Real.log (w150149 w) ≤ Real.log (w225675 w) ∧ 0 < v663616 w := by
  obtain ⟨hp, hdvd⟩ := w767443 w
  have hlt : w (w150149 w : F) < 1 := (hdvd _).2 dvd_rfl
  have hpos : 0 < w (w150149 w : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hn := w763459 w
  refine ⟨?_, ?_, ?_⟩
  · rw [v663616, ← Real.log_inv]
    exact Real.log_le_log (by linarith) ((le_inv_comm₀ hpos (by linarith)).1 (w179779 w hlt))
  · have h0 : 0 < Ideal.absNorm w.maximalIdeal.asIdeal := by
      unfold w225675 at hn; exact_mod_cast one_pos.trans hn
    refine Real.log_le_log (by exact_mod_cast hp.pos) ?_
    unfold w225675
    exact_mod_cast Nat.le_of_dvd h0 (w291232 w)
  · rw [v663616, neg_pos]
    exact Real.log_neg hpos hlt
theorem w243097 {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0 := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  have w728137 : ∏ᶠ w : FinitePlace F, w x = ∏ w ∈ hfin.toFinset, w x :=
    finprod_eq_prod_of_mulSupport_subset _ (by simp)
  have hsum : ∑ᶠ w : FinitePlace F, Real.log (w x) = ∑ w ∈ hfin.toFinset, Real.log (w x) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    exact fun h => hw (by rw [h, Real.log_one])
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v x) =
      Real.log (∏ v : InfinitePlace F, v x ^ v.mult) := by
    rw [Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne']
    simp only [Real.log_pow]
  rw [hsum, hinf, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.2 hx).ne', ← w728137,
    ← Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne')
      (w728137 ▸ Finset.prod_ne_zero_iff.2 fun w _ => (FinitePlace.pos_iff.2 hx).ne'),
    prod_abs_eq_one hx, Real.log_one]
theorem w632002 {ι : Type} [Fintype ι] {x : ι → F} (hx : x ≠ 0) :
    (Function.mulSupport fun w : FinitePlace F => ⨆ i, w (x i)).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine (Set.finite_iUnion fun i : {j // x j ≠ 0} =>
    (FinitePlace.hasFiniteMulSupport i.2 : Set.Finite _)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  refine hw (le_antisymm (ciSup_le fun j => ?_) ((h ⟨i₀, hi₀⟩).symm.le.trans
    (Finite.le_ciSup_of_le i₀ le_rfl)))
  rcases eq_or_ne (x j) 0 with h0 | h0
  · simp [h0]
  · exact (h ⟨j, h0⟩).le

theorem w074820 {ι : Type} [Fintype ι] {x : ι → F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (⨆ i, w (x i))).Finite ∧ logHeight x =
      ∑ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (x i)) + ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w (x i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i) := fun w =>
    (FinitePlace.pos_iff.2 hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (x i) := fun v =>
    (InfinitePlace.pos_iff.2 hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  refine ⟨(w632002 hx).subset fun w hw h1 => hw ?_, ?_⟩
  · simp only [h1, Real.log_one]
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hinf v) _).ne'
      (finprod_induction (0 < ·) one_pos (fun _ _ => _root_.mul_pos) hfin).ne',
    Real.log_prod fun v _ => (pow_pos (hinf v) _).ne', Real.log_finprod hfin]
  simp only [Real.log_pow]
theorem w011457 {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 F))
    [P.IsMaximal] (hP : P.under ℤ = Ideal.span {(p : ℤ)}) (h2 : (p : 𝓞 F) ∉ P ^ 2) :
    ¬ P ∣ differentIdeal ℤ (𝓞 F) := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime w903077.ne_zero).mpr w903077).isMaximal (by simpa using w903077.ne_zero)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Finite.of_equiv _ (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  have hI : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 F)} := by
    simp [Ideal.map_span]
  have hIP : Ideal.span {(p : 𝓞 F)} ≤ P := by
    rw [← hI, Ideal.map_le_iff_le_comap]
    exact (hP.symm ▸ le_rfl : Ideal.span {(p : ℤ)} ≤ P.under ℤ)
  have w713276 : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    simpa using hp.ne_zero
  obtain ⟨Q, hPQ, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime w713276 P
  generalize Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 F)})) = n at hIQ
  match n, hIQ with
  | 0, hIQ =>
    rw [pow_zero, one_mul] at hIQ
    rw [← hIQ, sup_eq_left.mpr hIP] at hPQ
    exact absurd hPQ (Ideal.IsMaximal.ne_top inferInstance)
  | 1, hIQ =>
    rw [pow_one] at hIQ
    exact not_dvd_differentIdeal_of_isCoprime ℤ P Q (Ideal.isCoprime_iff_sup_eq.mpr hPQ)
      (by rw [hI, hIQ])
  | n + 2, hIQ =>
    refine absurd ?_ h2
    have hmem : (p : 𝓞 F) ∈ P ^ (n + 2) * Q := by
      rw [← hIQ]
      exact Ideal.mem_span_singleton_self _
    have hle : P ^ (n + 2) * Q ≤ P ^ 2 :=
      Ideal.mul_le_left.trans (Ideal.pow_le_pow_right (show 2 ≤ n + 2 by omega))
    exact hle hmem

theorem w523152 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x y : F) :
    FinitePlace.mk v x < FinitePlace.mk v y ↔ v.valuation F x < v.valuation F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt

theorem w312215 {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ discr F) :
    ∃ (w : FinitePlace F) (x : F), w150149 w = p ∧ w x < 1 ∧ w (p : F) < w x := by
  have hD : p ∣ (differentIdeal ℤ (𝓞 F)).absNorm := by
    rw [NumberField.absNorm_differentIdeal F (𝓞 F)]
    exact Int.natCast_dvd.mp h
  obtain ⟨P, w044968, w577635, w883164⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hD
  have h2 : (p : 𝓞 F) ∈ P ^ 2 := by
    by_contra h2
    exact w011457 hp P w577635 h2 w883164
  have w417569 : P ≠ ⊥ := by
    rintro rfl
    have : (p : ℤ) ∈ (⊥ : Ideal (𝓞 F)).under ℤ := w577635 ▸ Ideal.mem_span_singleton_self _
    simp [hp.ne_zero] at this
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, w044968.isPrime, w417569⟩
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have w236690 : v.valuation F (π : F) = WithZero.exp (-1 : ℤ) := by
    rw [← hπ, ← v.valuation_of_algebraMap (K := F)]
  have hvp : v.valuation F (p : F) < v.valuation F (π : F) := by
    rw [w236690, ← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap (K := F)]
    refine lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem _ 2).mpr h2) ?_
    exact WithZero.exp_lt_exp.mpr (by norm_num)
  have w237831 : FinitePlace.mk v (π : F) < 1 := by
    rw [← map_one (FinitePlace.mk v), w523152, w236690, map_one,
      ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by norm_num)
  have hp1 : FinitePlace.mk v (p : F) < FinitePlace.mk v (π : F) :=
    (w523152 v _ _).mpr hvp
  refine ⟨FinitePlace.mk v, π, ?_, w237831, hp1⟩
  have hspec := w767443 (FinitePlace.mk v)
  exact (Nat.prime_dvd_prime_iff_eq hspec.1 hp).mp ((hspec.2 p).mp (hp1.trans w237831))

open Classical in
def w473002 {B κ : Type} (L : FinitePlace F → ℝ) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - if ∃ i, w (u (b w) i) ≠ 1 then L w else 0)

variable [Algebra F F']
theorem w355250 (w' : FinitePlace F') (x : F) :
    w' (algebraMap F F' x) = FinitePlace.mk (w'.maximalIdeal.under (𝓞 F)) x ^
      (w'.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w'.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : w'.maximalIdeal.asIdeal.LiesOver (w'.maximalIdeal.under (𝓞 F)).asIdeal := ⟨rfl⟩
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w']
  exact FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (w'.maximalIdeal.under (𝓞 F)) w'.maximalIdeal x

theorem w505947 (w' : FinitePlace F') (w : FinitePlace F) :
    FinitePlace.mk (w'.maximalIdeal.under (𝓞 F)) = w ↔
      w'.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_eq_iff, Ideal.liesOver_iff, eq_comm]
  exact IsDedekindDomain.HeightOneSpectrum.ext_iff

theorem w048754 (p : Ideal (𝓞 F)) [p.IsMaximal] :
    ∑ q : p.primesOver (𝓞 F'), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) =
      finrank F F' := by
  rw [Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 F') F']

theorem w587540 : ∃ (ρ : FinitePlace F' → FinitePlace F) (m : FinitePlace F' → ℕ),
    (∀ w', 0 < m w' ∧ ∀ x, w' (algebraMap F F' x) = ρ w' x ^ m w') ∧
    ∀ w, ∃ s : Finset (FinitePlace F'), (∀ w', w' ∈ s ↔ ρ w' = w) ∧ ∑ w' ∈ s, m w' = finrank F F' := by
  refine ⟨fun w' => FinitePlace.mk (w'.maximalIdeal.under (𝓞 F)),
    fun w' => w'.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w'.maximalIdeal.asIdeal.inertiaDeg (𝓞 F),
    fun w' => ⟨_root_.mul_pos (Ideal.ramificationIdx_pos _ (𝓞 F)) (Ideal.inertiaDeg_pos _ (𝓞 F)),
      w355250 w'⟩, fun w => ?_⟩
  classical
  set P := w.maximalIdeal
  have := P.isMaximal
  let g : P.asIdeal.primesOver (𝓞 F') → FinitePlace F' := fun q =>
    FinitePlace.mk ⟨q.1, q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot q.1⟩
  have hg : ∀ q, (g q).maximalIdeal.asIdeal = q.1 := fun q => by
    simp only [g, FinitePlace.maximalIdeal_mk]
  have hinj : Function.Injective g := fun q q' h => Subtype.ext (by rw [← hg q, ← hg q', h])
  refine ⟨Finset.univ.image g, fun w' => ?_, ?_⟩
  · rw [Finset.mem_image, w505947]
    constructor
    · rintro ⟨q, -, rfl⟩
      rw [hg]
      exact q.2.2
    · intro h
      refine ⟨⟨w'.maximalIdeal.asIdeal, w'.maximalIdeal.isPrime, h⟩, Finset.mem_univ _, ?_⟩
      exact FinitePlace.mk_maximalIdeal w'
  · rw [Finset.sum_image fun q _ q' _ h => hinj h]
    simp_rw [hg]
    exact w048754 P.asIdeal
theorem w548395 {K : Type} [Field K] [NumberField K]
    (h : InfinitePlace K → ℝ) :
    ∑ v : InfinitePlace K, v.mult * h v = ∑ φ : K →+* ℂ, h (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ : K →+* ℂ => InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

open Classical in
theorem w743782 (ψ : F →+* ℂ) :
    (Finset.univ.filter fun φ : F' →+* ℂ => φ.comp (algebraMap F F') = ψ).card =
      finrank F F' := by
  let : Algebra F ℂ := ψ.toAlgebra
  rw [← AlgHom.card F F' ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ => ?_) AlgHom.coe_ringHom_injective.injOn
    fun φ hφ => ?_).symm
  · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    ext x
    exact σ.commutes x
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hφ
    refine ⟨{ φ with commutes' := fun x => ?_ }, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hφ]
    rfl

theorem v451103 (f : InfinitePlace F → ℝ) : ∑ v : InfinitePlace F', v.mult * f (v.comap (algebraMap F F')) =
    finrank F F' * ∑ v : InfinitePlace F, v.mult * f v := by
  classical
  rw [w548395, w548395,
    Finset.mul_sum]
  simp only [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun φ : F' →+* ℂ => φ.comp (algebraMap F F'))]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  exact_mod_cast w743782 ψ
theorem w729128 {X Y : Type} (ρ : Y → X) (m : Y → ℕ) (n : ℕ)
    (h : ∀ w, ∃ s : Finset Y, (∀ w', w' ∈ s ↔ ρ w' = w) ∧ ∑ w' ∈ s, m w' = n) (f : X → ℝ)
    (hf : (Function.support f).Finite) :
    (Function.support fun y => m y * f (ρ y)).Finite ∧ ∑ᶠ y, m y * f (ρ y) = n * ∑ᶠ x, f x := by
  classical
  choose s hs hsum using h
  have hsupp : (Function.support fun y => (m y : ℝ) * f (ρ y)) ⊆ ↑(hf.toFinset.biUnion s) := by
    intro y hy
    have hfy : f (ρ y) ≠ 0 := right_ne_zero_of_mul hy
    rw [Finset.coe_biUnion, Set.mem_iUnion₂]
    exact ⟨ρ y, by simpa using hfy, (hs (ρ y) y).2 rfl⟩
  refine ⟨(hf.toFinset.biUnion s).finite_toSet.subset hsupp, ?_⟩
  have hdisj : Set.PairwiseDisjoint (↑hf.toFinset : Set X) s := by
    intro x _ x' _ hxx'
    exact Finset.disjoint_left.2 fun y hy hy' => hxx' (((hs x y).1 hy).symm.trans ((hs x' y).1 hy'))
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_biUnion hdisj,
    finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun y => (m y : ℝ) * f x) fun y hy => by rw [(hs x y).1 hy],
    ← Finset.sum_mul, ← Nat.cast_sum, hsum]
theorem w574390 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (n : ℕ) : ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i => pow_le_pow_left₀ (hf i) ?_ n) ?_
  · exact le_ciSup (Set.finite_range f).bddAbove i
  · rw [← hj]
    exact le_ciSup (Set.finite_range fun i => f i ^ n).bddAbove j
theorem w248015 {ι : Type} [Fintype ι] (x : ι → F) :
    logHeight (fun i => algebraMap F F' (x i)) = finrank F F' * logHeight x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i : ι => algebraMap F F' ((0 : ι → F) i)) = 0 := funext fun i => by simp
    rw [h0, logHeight_zero, logHeight_zero, mul_zero]
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨k⟩
  have hx' : (fun i => algebraMap F F' (x i)) ≠ 0 := fun h =>
    hk ((algebraMap F F').injective ((congrFun h k).trans (map_zero _).symm))
  obtain ⟨hsupp, hF⟩ := w074820 hx
  rw [(w074820 hx').2, hF]
  obtain ⟨ρ, m, hm, hs⟩ := w587540 (F := F) (F' := F')
  have hfin : ∀ w' : FinitePlace F', Real.log (⨆ i, w' (algebraMap F F' (x i))) =
      m w' * Real.log (⨆ i, ρ w' (x i)) := fun w' => by
    simp only [(hm w').2]
    rw [w574390 _ (fun i => by positivity), Real.log_pow]
  have hinf : ∀ v : InfinitePlace F', Real.log (⨆ i, v (algebraMap F F' (x i))) =
      Real.log (⨆ i, (v.comap (algebraMap F F')) (x i)) := fun v => by
    simp only [InfinitePlace.comap_apply]
  simp only [hfin, hinf]
  rw [v451103 (fun v => Real.log (⨆ i, v (x i))),
    (w729128 ρ m _ hs (fun w => Real.log (⨆ i, w (x i))) hsupp).2, mul_add]
theorem w545838 {w' : FinitePlace F'} {w : FinitePlace F} {m : ℕ} (hm : 0 < m)
    (hw : ∀ x, w' (algebraMap F F' x) = w x ^ m) : v663616 w' = m * v663616 w := by
  have w985368 : w150149 w' = w150149 w := by
    unfold w150149
    congr 1
    ext n
    have hn := hw n
    rw [map_natCast] at hn
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hn,
      pow_lt_one_iff_of_nonneg (apply_nonneg w _) hm.ne']
  unfold v663616
  rw [w985368, ← map_natCast (algebraMap F F') (w150149 w), hw, Real.log_pow]
  ring

theorem w593057 {κ : Type} {w' : FinitePlace F'} {w : FinitePlace F} {m : ℕ}
    (hm : 0 < m) (hw : ∀ x, w' (algebraMap F F' x) = w x ^ m) (y : F) (z : κ → F)
    [Decidable (∃ i, w' (algebraMap F F' (z i)) ≠ 1)] [Decidable (∃ i, w (z i) ≠ 1)] :
    Real.log (w' (algebraMap F F' y)) -
        (if ∃ i, w' (algebraMap F F' (z i)) ≠ 1 then v663616 w' else 0) ≤
      m * (Real.log (w y) - if ∃ i, w (z i) ≠ 1 then Real.log (w225675 w) else 0) := by
  have hiff : (∃ i, w' (algebraMap F F' (z i)) ≠ 1) ↔ ∃ i, w (z i) ≠ 1 := by
    simp only [hw, ne_eq, pow_eq_one_iff_of_nonneg (apply_nonneg w _) hm.ne']
  have hle := mul_le_mul_of_nonneg_left (w261742 w).1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  rw [hw, Real.log_pow, w545838 hm hw]
  split_ifs with h1 h2 h2
  · linarith
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · simp

theorem w873062 {B κ : Type} [Finite B] [Finite κ] {j : B → F}
    {u : B → κ → F} (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (φ : FinitePlace F → ℝ)
    (hφ : ∀ w, (∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1) → φ w = 0) :
    (Function.support φ).Finite := by
  refine (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (h0 β).1).union
    (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport ((h0 β).2 i))).subset ?_
  intro w hw
  by_contra hn
  simp only [Set.mem_iUnion, Set.mem_union, Function.mem_mulSupport, not_exists, not_or,
    not_not] at hn
  exact hw (hφ w hn)

theorem w870797 {X Y : Type} (ρ : Y → X) (m : Y → ℕ) (n : ℕ)
    (h : ∀ w, ∃ s : Finset Y, (∀ w', w' ∈ s ↔ ρ w' = w) ∧ ∑ w' ∈ s, m w' = n) {f : Y → ℝ}
    {g : X → ℝ} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hfg : ∀ y, f y ≤ m y * g (ρ y)) : ∑ᶠ y, f y ≤ n * ∑ᶠ x, g x := by
  obtain ⟨hfin, heq⟩ := w729128 ρ m n h g hg
  rw [← heq]
  exact finsum_le_finsum hf hfin hfg

theorem w694998 {B : Type} (j : B → F) (h0 : ∀ β, j β ≠ 0)
    (a : InfinitePlace F' → B) (a₀ : InfinitePlace F → B)
    (ha₀ : ∀ (v : InfinitePlace F) β, v (j β) ≤ v (j (a₀ v))) :
    ∑ v : InfinitePlace F', v.mult * Real.log (v (algebraMap F F' (j (a v)))) ≤
      finrank F F' * ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a₀ v))) := by
  rw [← v451103 (fun v => Real.log (v (j (a₀ v))))]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← InfinitePlace.comap_apply]
  exact Real.log_le_log (InfinitePlace.pos_iff.2 (h0 _)) (ha₀ _ _)

theorem w654980 {B κ : Type} [Fintype B] [Fintype κ] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0)
    (c : ℝ) (h : ∀ a b, w473002 (fun w => Real.log (w225675 w)) j u a b ≤ c) (a b) :
    w473002 v663616 (fun β => algebraMap F F' (j β)) (fun β i => algebraMap F F' (u β i)) a b ≤ finrank F F' * c := by
  obtain ⟨ρ, m, hm, hs⟩ := w587540 (F := F) (F' := F')
  have : Nonempty B := ⟨a (Classical.arbitrary _)⟩
  choose a₀ ha₀ using fun v : InfinitePlace F => Finite.exists_max fun β => v (j β)
  classical
  choose b₀ hb₀ using fun w : FinitePlace F => Finite.exists_max fun β =>
    Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then Real.log (w225675 w) else 0
  have hc := h a₀ b₀
  unfold w473002 at hc ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  rw [mul_add]
  refine add_le_add (w694998 j (fun β => (h0 β).1) a a₀ ha₀)
    (w870797 ρ m _ hs ?_ ?_ ?_)
  · exact w873062 (F := F') (j := fun β => algebraMap F F' (j β))
      (u := fun β i => algebraMap F F' (u β i))
      (fun β => ⟨by simpa using (h0 β).1, fun i => by simpa using (h0 β).2 i⟩) _
      fun w hw => by simp [hw]
  · exact w873062 h0 _ fun w hw => by simp [hw]
  · intro w'
    obtain ⟨hpos, hw⟩ := hm w'
    have h1 := w593057 hpos hw (j (b w')) (u (b w'))
    have h2 := mul_le_mul_of_nonneg_left (hb₀ (ρ w') (b w'))
      (Nat.cast_nonneg (m w') : (0 : ℝ) ≤ m w')
    split_ifs at h1 h2 ⊢ <;> linarith
end

end
end w955610
