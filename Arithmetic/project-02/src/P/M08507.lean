import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w775065

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w689021 (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : w096939 j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def v187697 (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | w096939 j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem w990966 {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ v187697 j ↔ w096939 j f := Iff.rfl

theorem w517774 {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem w412376 [CharZero k] (e : w900437) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : w782387 k K g) {φ c : K} (hφ : (j φ).order < 0) (w782749 : w096939 j φ) (hc : c ≠ 0)
    (w734129 : w096939 j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, w096939 j q ∧ aeval φ P = c * q := by
  obtain ⟨w592256, hfd, -⟩ := hK.2 φ (w517774 hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ w592256 hfd
  obtain ⟨r, hr, hr0, m, hm, w670618⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← w670618, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ v187697 j := Algebra.adjoin_le (Set.singleton_subset_iff.2 w782749)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (w990966).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ w734129 _


theorem w018721 (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : w096939 j f) : j f ∈ w801563 j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def v891008 (j : K →ₐ[k] k⸨X⸩) : v187697 j →ₐ[k] w801563 j :=
  (j.comp (v187697 j).val).codRestrict (w801563 j) fun f => w018721 j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : w801563 j →+* ℂ) : v187697 j →+* ℂ :=
  χ.comp (v891008 j).toRingHom

theorem w875580 (j : K →ₐ[k] k⸨X⸩) (χ : w801563 j →+* ℂ) {f : K} (hf : f ∈ v187697 j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, w018721 j hf⟩ := rfl

theorem w484630 (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : w801563 j →+* ℂ)
    (hχ : χ.comp (algebraMap k (w801563 j)) = σ) :
    (pull j χ).comp (algebraMap k (v187697 j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem w601054 {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem w804222 {j : K →ₐ[k] k⸨X⸩} (ε : v187697 j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (v187697 j)) = σ) {φ c q : K} (w782749 : φ ∈ v187697 j) (w734129 : c ∈ v187697 j)
    (w884245 : q ∈ v187697 j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, w734129⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, w782749⟩) = 0 := by
  have e : aeval (⟨φ, w782749⟩ : v187697 j) P = ⟨c, w734129⟩ * ⟨q, w884245⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (v187697 j) ⟨φ, w782749⟩
  rw [← w601054 ε hε, e, map_mul, h, zero_mul]

theorem w102372 :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem w187416 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 w253539 f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : w253539 ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * w253539) :
    D f * (2 * w253539 * aeval x0 s ^ 2) = 2 * w253539 * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * w253539) * aeval x0 s - (aeval x0 p + aeval x0 q * w253539) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * w253539 * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * w253539 * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem w241848 (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem w598587 (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [w241848 r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem w409045 (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, w598587 hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, w598587 hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [w241848 r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem w446243 (hε : ε.comp (algebraMap k B) = σ) {y : K} (w924030 : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, w924030⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have w237598 : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have w419551 : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, w598587 hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, w598587 hc hcx p w237598⟩ +
        ⟨_, w598587 hc hcx q w419551⟩ * ⟨_, w924030⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [w409045 ε hc hcx hε s hsN h0, w409045 ε hc hcx hε p w237598 h0,
    w409045 ε hc hcx hε q w419551 h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, w924030⟩ = ε ⟨c, hc⟩ * (ε ⟨_, w924030⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem w088589 (hε : ε.comp (algebraMap k B) = σ) {y : K} (w924030 : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, w924030⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, w598587 hc hcx G le_rfl⟩ : B) =
      ⟨_, w924030⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [w409045 ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section w010849

def v156606 (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def v815277 (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem w779505 (n : ℤ) : IsOpen (v815277 n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def v498322 (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem w173515 {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ v815277 (4 * k + (i : ℕ))) : v498322 u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [v498322, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem w124997 {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ v815277 (4 * k + (i : ℕ)) ↔ u - v156606 i k ∈ v815277 k := by
  simp only [v815277, v156606, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def w189907 (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  v815277 (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - v156606 p.1 p.2) ⁻¹' U p.1

def w560302 (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, w189907 U p

def v248192 {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (v498322 u).1 (u - v156606 (v498322 u).1 (v498322 u).2)

theorem w735562 {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (w560302 U) :=
  isOpen_iUnion fun p => (w779505 _).inter ((hU p.1).preimage (by fun_prop))

theorem w540369 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ v815277 (4 * k + (i : ℕ))) : v248192 F u = F i (u - v156606 i k) := by
  simp only [v248192, w173515 hu]

theorem w483409 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ v815277 (4 * k + (i : ℕ))) : v248192 F =ᶠ[nhds u] fun v => F i (v - v156606 i k) :=
  Filter.eventually_of_mem ((w779505 _).mem_nhds hu) fun _ w573381 => w540369 F w573381

theorem w550897 {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ w560302 U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ v815277 (4 * k + (i : ℕ)) ∧ u - v156606 i k ∈ U i := by
  simp only [w560302, w189907, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem w232786 (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ v815277 (4 * k + (i : ℕ))) : deriv (v248192 Φ) u = deriv (Φ i) (u - v156606 i k) := by
  rw [(w483409 Φ hu).deriv_eq, deriv_comp_sub_const]

theorem w389678 {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (v248192 Φ) (w560302 U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := w550897.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - v156606 i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (w483409 Φ hs)).differentiableWithinAt

theorem w306101 {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (v248192 h) := by
  have : v248192 h = (fun q : ℂ × ℤ =>
      h (v498322 (q.2 : ℂ)).1 (q.1 - v156606 (v498322 (q.2 : ℂ)).1 (v498322 (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [v248192, v498322]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (v498322 (n : ℂ)).1).comp (measurable_id.sub_const (v156606 (v498322 (n : ℂ)).1 (v498322 (n : ℂ)).2))

end w010849

section w355524

theorem w073726 : Pairwise (Function.onFun Disjoint v815277) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem w894191 (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    w189907 U (i, k) = (fun u => u - v156606 i k) ⁻¹' (v815277 k ∩ U i) := by
  ext u
  simp only [w189907, Set.mem_inter_iff, Set.mem_preimage, w124997]

theorem w622043 {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in w560302 U, v248192 h u * ‖deriv (v248192 Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in w189907 U p, v248192 h u * ‖deriv (v248192 Φ) u‖ₑ ^ 2 =
      ∫⁻ z in v815277 p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (v815277 k ∩ U i) := ((w779505 k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in v815277 k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (v156606 i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← w894191]
    refine setLIntegral_congr_fun ((w894191 U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [w540369 h hu.1, w232786 Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((w779505 k).inter (hU i)).measurableSet)
    (fun m n hmn => (w073726 hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def v094498 : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem w656997 : volume v094498 = 0 := by
  have hl : v094498 = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [v094498]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem w348060 {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ v094498)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right w656997)

theorem w326524 {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ v094498)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ w560302 U | v248192 Φ u = T ∧ deriv (v248192 Φ) u ≠ 0}, v248192 h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz w650175 ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, w650175⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + v156606 i ⌊z.re⌋ ∈ v815277 (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz w650175
    rw [w124997, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz w650175 ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ w560302 U | v248192 Φ u = T ∧ deriv (v248192 Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + v156606 x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, w650175, hd⟩ := x
      have hm := hs i z hz w650175
      refine ⟨w550897.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [w540369 Φ hm, add_sub_cancel_right, w650175]
      · rw [w232786 Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, w650175, hd⟩ ⟨i', z', hz', w118144, hd'⟩ hee
    have hu : z + v156606 i ⌊z.re⌋ = z' + v156606 i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := w173515 (hs i z hz w650175)
    have h2 := w173515 (hs i' z' hz' w118144)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), v248192 h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, w650175, hd⟩ := z
        simp only [e]
        rw [w540369 h (hs i z hz w650175), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => v248192 h u.1)

theorem w054619 (w286610 : w271827) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ v094498)) = 0 :=
    measure_iUnion_null fun i => w348060 (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ w560302 U | v248192 Φ u = T ∧ deriv (v248192 Φ) u ≠ 0}, v248192 h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact w326524 Φ h hT
    _ ≤ ∫⁻ u in w560302 U, v248192 h u * ‖deriv (v248192 Φ) u‖ₑ ^ 2 :=
        w286610 _ _ _ (w735562 hU) (w389678 hU hΦ) (w306101 hh)
    _ ≤ _ := w622043 hU Φ hh

end w355524

section w735304

def w000703 (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def w375205 (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem w125248 (i : Fin 4) : w375205 i ^ 2 * w000703 i = 1 := by
  fin_cases i <;> simp [w375205, w000703]

def w059037 (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := w375205 i * (w000703 i * Gc.eval z) ^ (2⁻¹ : ℂ)

def v202846 (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | w000703 i * Gc.eval z ∈ Complex.slitPlane}

theorem w248688 (Gc : ℂ[X]) (i : Fin 4) : IsOpen (v202846 Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem w206020 (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : w059037 Gc i z ^ 2 = Gc.eval z := by
  rw [w059037, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, w125248, one_mul]

theorem w737625 {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ v202846 Gc i) : w059037 Gc i z ≠ 0 := by
  intro h
  have h2 := w206020 Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : w000703 i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem w304319 {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ v202846 Gc i) :
    HasDerivAt (w059037 Gc i) ((derivative Gc).eval z / (2 * w059037 Gc i z)) z := by
  have hd : HasDerivAt (fun z => w000703 i * Gc.eval z) (w000703 i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (w375205 i)
  refine h.congr_deriv ?_
  have hb := w737625 hz
  have hs : (w000703 i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [w059037, h0, mul_zero]
  have e1 : (w000703 i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((w000703 i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, w059037]
  have hk := w125248 i
  have hbf : w375205 i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (w000703 i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc w375205 i * (2⁻¹ * r⁻¹ * (w000703 i * (derivative Gc).eval z))
      = (w375205 i ^ 2 * w000703 i) * (derivative Gc).eval z / (2 * (w375205 i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem w726912 {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ v202846 Gc i ∧ w059037 Gc i z = w := by
  have key : ∀ i, z ∈ v202846 Gc i → w059037 Gc i z = w ∨ w059037 Gc i z = -w := by
    intro i _
    have h := w206020 Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, w375205 (i + 1 + 1 - 1 - 1) = w375205 i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have w918091 : z ∈ v202846 Gc 0 := by simpa [v202846, w000703] using hs
    have w860464 : z ∈ v202846 Gc 1 := by simpa [v202846, w000703] using hs
    rcases key 0 w918091 with h | h
    · exact ⟨0, w918091, h⟩
    · refine ⟨1, w860464, ?_⟩
      have : w059037 Gc 1 z = -w059037 Gc 0 z := by simp [w059037, w375205, w000703]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun w795422 => hG (Complex.ext w795422 hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ v202846 Gc 2 := by simpa [v202846, w000703] using hs'
    have w977972 : z ∈ v202846 Gc 3 := by simpa [v202846, w000703] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, w977972, ?_⟩
      have : w059037 Gc 3 z = -w059037 Gc 2 z := by simp [w059037, w375205, w000703]
      rw [this, h, neg_neg]

end w735304

section w738162

def w743370 {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def w647708 {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem w368070 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (w743370 G Q S).map f = w743370 (G.map f) (Q.map f) (S.map f) := by
  simp [w743370, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem w132997 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (w647708 P S).map f = w647708 (P.map f) (S.map f) := by
  simp [w647708, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem v341076 [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have w029106 : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => w029106 (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact w029106 h

theorem w697932 {Gc w719490 w993658 Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ v202846 Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (w719490.eval z + w993658.eval z * w059037 Gc i z) / Sc.eval z)
      (((w743370 Gc w993658 Sc).eval z + (w647708 w719490 Sc).eval z * w059037 Gc i z) /
        (2 * w059037 Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((w719490.hasDerivAt z).add ((w993658.hasDerivAt z).mul (w304319 hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := w737625 hz
  have hsq := w206020 Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, w743370, w647708, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative w993658).eval z * Sc.eval z - 2 * w993658.eval z * (derivative Sc).eval z) * hsq

theorem w185177 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 w253539 f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : w253539 ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * w253539) :
    D f * (2 * w253539 * aeval x0 s ^ 2) = aeval x0 (w743370 G q s) + aeval x0 (w647708 p s) * w253539 := by
  rw [w187416 D hx hy hf]
  simp only [w743370, w647708, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem v772921 {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (w477261 : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := w477261 f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, w601054 ε₁ h₁, w601054 ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem w079297 [CharZero k] (e : w900437) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : w782387 k K g)
    (w473837 : ∀ f : K, ∃ c ≠ 0, w096939 j c ∧ w096939 j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ w096939 j D ∧
      (∀ l, w096939 j (E l)) ∧ ∀ f, w096939 j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨w592256, hfd, -⟩ := hK.2 φ (w517774 hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ w592256 hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d w579870 w227239 w375690 using fun l : s => w473837 (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => w579870 l, ?_, ?_, ?_⟩
  · exact (w990966).1 (Subalgebra.prod_mem _ fun l _ => w227239 l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show w096939 j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (w990966).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => w227239 l') (w375690 l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := w689021 j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem w026956 [CharZero k] (e : w900437) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : w782387 k K g)
    {φ : K} (hφ : (j φ).order < 0) (w782749 : w096939 j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : w096939 j u) :
    {T : ℂ | ∃ χ : w801563 j →+* ℂ, χ.comp (algebraMap k (w801563 j)) = σ ∧
      χ ⟨j φ, w018721 j w782749⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, w884245, hP⟩ := w412376 e j hK hφ w782749 hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact w804222 (pull j χ) (w484630 j χ hχ) w782749 huo w884245 hP h0

theorem w161902 {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem w427319 {w548366 w022760 w245918 w044465 w117227 w966260 N2 w : ℂ} (w361782 : w245918 ≠ 0) (hS : w117227 ≠ 0) (hw : w ≠ 0)
    (hd : w548366 + w022760 * w ≠ 0) (hp : w966260 + N2 * w ≠ 0) (hm : w966260 - N2 * w ≠ 0) :
    (w548366 * (2 * w044465 * w117227 ^ 2 * w966260) + w022760 * -(2 * w044465 * w117227 ^ 2 * N2) * w ^ 2 +
      (w548366 * -(2 * w044465 * w117227 ^ 2 * N2) + w022760 * (2 * w044465 * w117227 ^ 2 * w966260)) * w) /
        (w245918 * (w966260 ^ 2 - N2 ^ 2 * w ^ 2)) / ((w548366 + w022760 * w) / w245918) =
      w044465 / (w * ((w966260 + N2 * w) / (2 * w * w117227 ^ 2))) := by
  have e : w548366 * (2 * w044465 * w117227 ^ 2 * w966260) + w022760 * -(2 * w044465 * w117227 ^ 2 * N2) * w ^ 2 +
      (w548366 * -(2 * w044465 * w117227 ^ 2 * N2) + w022760 * (2 * w044465 * w117227 ^ 2 * w966260)) * w =
      2 * w044465 * w117227 ^ 2 * (w548366 + w022760 * w) * (w966260 - N2 * w) := by ring
  have e2 : w966260 ^ 2 - N2 ^ 2 * w ^ 2 = (w966260 + N2 * w) * (w966260 - N2 * w) := by ring
  have hm' : w966260 - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : w966260 + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end w738162

end w775065

theorem w775065 : w500230 := by
  intro e w918528 w831843 w286610 k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ w749115
  classical
  obtain ⟨h2, hsep, w795580, -⟩ := hG
  have w914767 : 0 < G.natDegree := by omega
  have w688451 : 2 ≤ G.natDegree := by omega
  have w736210 : G ≠ 0 := fun h => by simp [h] at w795580
  obtain ⟨w637911, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => w637911 ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G w736210; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨w425015, w782749, hφ⟩ := e.w370232 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, w473837⟩ := e.w658876 k K g j hgen ⟨_, ht⟩
  obtain ⟨w618899, -⟩ := e.w160900 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := w831843 k K G x y h2 hsep w914767 hH
  obtain ⟨c1, w450995, w823244, w915092⟩ := w473837 x
  obtain ⟨c2, w589096, w384823, w260108⟩ := w473837 y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero w450995 w589096
  have w734129 : c1 * c2 ∈ w775065.v187697 j := Subalgebra.mul_mem _ w823244 w384823
  have hcx : c1 * c2 * x ∈ w775065.v187697 j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ w915092 w384823
  have w924030 : c1 * c2 * y ∈ w775065.v187697 j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ w823244 w260108
  obtain ⟨⟨P, Q, S, hS0, w290478⟩, -⟩ := hrep w425015
  obtain ⟨D, hD⟩ := w918528 k
  have w252782 : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, w775065.w102372]
  have w931535 : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have w591876 : j w425015 * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j w290478
  have w217055 := w775065.w185177 D w252782 w931535 w591876
  set n1 := w775065.w743370 G Q S with hn1
  set w570428 := w775065.w647708 P S with hn2
  set ν := aeval x n1 + aeval x w570428 * y with hν
  have w430668 : j ν = aeval (j x) n1 + aeval (j x) w570428 * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have w839087 : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have w403120 : j y ≠ 0 := (map_ne_zero j).2 hy0
  have w599158 : D (j w425015) ≠ 0 := by rw [hD]; exact w775065.v341076 hφ
  have w221587 : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [w430668, ← w217055] at h'
    have w640264 : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero w599158 (mul_ne_zero (mul_ne_zero w640264 w403120) (pow_ne_zero 2 w839087)) h'
  have hν' : aeval x n1 - aeval x w570428 * y ≠ 0 := by
    intro h
    have h' := hind n1 (-w570428) (by rw [map_neg]; linear_combination h)
    apply w221587; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - w570428 ^ 2 * G with w358442
  have hm : aeval x m = ν * (aeval x n1 - aeval x w570428 * y) := by
    simp only [w358442, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x w570428) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero w221587 hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with w388461
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * w570428)) * y := by
    rw [hm, w388461]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, w579870, w227239, w660574⟩ := w473837 f
  obtain ⟨⟨pd, w914363, sd, w467181, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * w570428) with hB
  have w583351 : d * f * aeval x (sd * m) = aeval x (pd * A + w914363 * B * G) +
      aeval x (pd * B + w914363 * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x w914363 * aeval x B) * hy
  have hφA : j w425015 ∈ w801563 j := w775065.w018721 j w782749
  have w143579 : j d ∈ w801563 j := w775065.w018721 j w227239
  have w281079 : j (d * f) ∈ w801563 j := w775065.w018721 j w660574
  refine ⟨⟨j w425015, hφA⟩, ⟨j (d * f), w281079⟩, ⟨j d, w143579⟩, ?_, ?_, ?_⟩
  · intro h; exact w579870 ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j w425015) ^ 1
    rw [pow_one, ← hD]
    have w713276 : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have w640264 : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero w640264 w403120) (pow_ne_zero 2 w839087)
    have w718020 : D (j w425015) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff w713276,
        w430668]
      exact w217055
    rw [w718020, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [w388461]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, w387423, E, w048862, w588217, w897846, w477261⟩ := w775065.w079297 e j hgen w473837 hφ
    obtain ⟨⟨w184345, w989692, w563522, w443000, w378662⟩, -⟩ := hrep w387423
    choose pE w770846 w392112 w544689 w939143 using fun l => (hrep (E l)).1
    set c := c1 * c2 with w839225
    set Gc := G.map σ with w568790
    set w719490 := P.map σ with hPc
    set w993658 := Q.map σ with w894379
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => w775065.v202846 Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (w719490.eval z + w993658.eval z * w775065.w059037 Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (w775065.w059037 Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (w775065.w248688 Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have w469143 : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (w775065.w697932 hz.1 hz.2).differentiableAt.differentiableWithinAt
    have w844297 : ∀ i, Measurable (hh i) := fun i => by
      have w751357 : Measurable (w775065.w059037 Gc i) := by
        unfold w775065.w059037
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (w751357.mul (measurable_deriv _))).enorm.pow_const 2
    have w542925 : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ w775065.v187697 j := fun r =>
      w775065.w598587 w734129 hcx r le_rfl
    have w199960 : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (w801563 j →+* ℂ) → Prop := fun χ =>
      w775065.pull j χ ⟨c, w734129⟩ ≠ 0 ∧ w775065.pull j χ ⟨c * y, w924030⟩ ≠ 0 ∧
      w775065.pull j χ ⟨_, w542925 S⟩ ≠ 0 ∧ w775065.pull j χ ⟨_, w542925 m⟩ ≠ 0 ∧
      w775065.pull j χ ⟨d, w227239⟩ ≠ 0 ∧ w775065.pull j χ ⟨_, w542925 sd⟩ ≠ 0 ∧
      w775065.pull j χ ⟨w387423, w588217⟩ ≠ 0 ∧ w775065.pull j χ ⟨_, w542925 w563522⟩ ≠ 0 ∧
      ∀ l, w775065.pull j χ ⟨_, w542925 (w392112 l)⟩ ≠ 0
    let w757149 : Set ℂ := {T | ∃ χ : w801563 j →+* ℂ, χ.comp (algebraMap k (w801563 j)) = σ ∧
      χ ⟨j w425015, hφA⟩ = T ∧ ¬ good χ}
    have w373821 : w757149.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : w096939 j u) =>
        w775065.w026956 e j hgen hφ w782749 σ hu0 huo
      refine (((((((((Z _ hc0 w734129).union (Z _ (mul_ne_zero hc0 hy0) w924030)).union
        (Z _ (w199960 S hS0) (w542925 S))).union (Z _ (w199960 m hmp) (w542925 m))).union
        (Z _ w579870 w227239)).union (Z _ (w199960 sd w467181) (w542925 sd))).union (Z _ w048862 w588217)).union
        (Z _ (w199960 w563522 w443000) (w542925 w563522))).union
        (Set.countable_iUnion fun l => Z _ (w199960 (w392112 l) (w544689 l)) (w542925 (w392112 l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have w423081 : ∀ T, T ∉ w757149 → (∑' χ : {χ : w801563 j →+* ℂ //
        χ.comp (algebraMap k (w801563 j)) = σ ∧ χ ⟨j w425015, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), w281079⟩ / χ.1 ⟨j d, w143579⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have w926297 : ∀ χ : w801563 j →+* ℂ, χ.comp (algebraMap k (w801563 j)) = σ →
          χ ⟨j w425015, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (w801563 j →+* ℂ) → ℂ := fun χ =>
        w775065.pull j χ ⟨c * x, hcx⟩ / w775065.pull j χ ⟨c, w734129⟩
      let w127315 : (w801563 j →+* ℂ) → ℂ := fun χ =>
        w775065.pull j χ ⟨c * y, w924030⟩ / w775065.pull j χ ⟨c, w734129⟩
      have key : ∀ χ : {χ : w801563 j →+* ℂ //
          χ.comp (algebraMap k (w801563 j)) = σ ∧ χ ⟨j w425015, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            w775065.w059037 Gc i (zc χ.1) = w127315 χ.1 ∧
            ‖χ.1 ⟨j (d * f), w281079⟩ / χ.1 ⟨j d, w143579⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795⟩ := w926297 χ h1 h2
        have hε := w775065.w484630 j χ h1
        have w503105 := w775065.w088589 (w775065.pull j χ) w734129 hcx hε w924030 hy w688451 g1
        have hw0 : w127315 χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, w751357⟩ := w775065.w726912 w503105 hw0
        have ev := fun r : k[X] =>
          w775065.w409045 (w775065.pull j χ) w734129 hcx hε r (le_refl r.natDegree) g1
        have w712974 : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply w731638; rw [ev S, h0, mul_zero]
        have w917482 : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply w969539; rw [ev m, h0, mul_zero]
        have w845679 : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply w393090; rw [ev sd, h0, mul_zero]
        have w836293 := w775065.w446243 (w775065.pull j χ) w734129 hcx hε w924030 w782749 w290478 g1 w712974
        have w441784 := w775065.w446243 (w775065.pull j χ) w734129 hcx hε w924030 w227239 hdr g1 w845679
        have w751420 := w775065.w446243 (w775065.pull j χ) w734129 hcx hε w924030 w660574 w583351 g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero w845679 w917482)
        have w197245 := (w775065.w697932 (w719490 := w719490) (w993658 := w993658) hzi w712974).deriv
        have hN : (m.map σ).eval (zc χ) = (w775065.w743370 Gc w993658 Sc).eval (zc χ) ^ 2 -
            (w775065.w647708 w719490 Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [w358442, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            w775065.w368070, w775065.w132997, eval_sub, eval_mul, eval_pow]
          rfl
        have w243587 : (w775065.w743370 Gc w993658 Sc).eval (zc χ) +
            (w775065.w647708 w719490 Sc).eval (zc χ) * w127315 χ ≠ 0 := by
          intro h0; apply w917482; rw [hN, ← w503105]; linear_combination
            ((w775065.w743370 Gc w993658 Sc).eval (zc χ) - (w775065.w647708 w719490 Sc).eval (zc χ) * w127315 χ) * h0
        have w298152 : (w775065.w743370 Gc w993658 Sc).eval (zc χ) -
            (w775065.w647708 w719490 Sc).eval (zc χ) * w127315 χ ≠ 0 := by
          intro h0; apply w917482; rw [hN, ← w503105]; linear_combination
            ((w775065.w743370 Gc w993658 Sc).eval (zc χ) + (w775065.w647708 w719490 Sc).eval (zc χ) * w127315 χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, w712974⟩, ?_, ?_, w751357, ?_⟩
        · show (w719490.eval _ + w993658.eval _ * w775065.w059037 Gc i _) / Sc.eval _ = T
          rw [w751357]
          exact w836293.symm.trans h2
        · show deriv (fun z => (w719490.eval z + w993658.eval z * w775065.w059037 Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [w197245, w751357]
          exact div_ne_zero w243587 (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 w712974))
        · show ‖χ ⟨j (d * f), w281079⟩ / χ ⟨j d, w143579⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (w775065.w059037 Gc i (zc χ) * deriv (fun z => (w719490.eval z + w993658.eval z *
              w775065.w059037 Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), w281079⟩ = w775065.pull j χ ⟨d * f, w660574⟩ := rfl
          have hb : χ ⟨j d, w143579⟩ = w775065.pull j χ ⟨d, w227239⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (w914363.map σ).eval (zc χ) * w127315 χ ≠ 0 := by
            intro h0; apply w120277; rw [w441784, h0, zero_div]
          rw [ha, hb, w751420, w441784, w197245, w751357]
          have w238543 : w127315 χ ^ 2 = (G.map σ).eval (zc χ) := w503105
          have w091956 : (w775065.w743370 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (w775065.w647708 (P.map σ) (S.map σ)).eval (zc χ) * w127315 χ ≠ 0 := w243587
          have w299827 : (w775065.w743370 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (w775065.w647708 (P.map σ) (S.map σ)).eval (zc χ) * w127315 χ ≠ 0 := w298152
          have w120293 : (S.map σ).eval (zc χ) ≠ 0 := w712974
          have w129952 : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (w775065.w743370 Gc w993658 Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, w775065.w368070]
            rfl
          have w374189 : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (w775065.w647708 w719490 Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, w775065.w132997]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have w772136 : (w775065.w743370 Gc w993658 Sc).eval (zc χ) ^ 2 -
              (w775065.w647708 w719490 Sc).eval (zc χ) ^ 2 * w127315 χ ^ 2 ≠ 0 := by
            rw [w503105]; rwa [hN] at w917482
          rw [w129952, w374189, hN, ← w238543]
          exact w775065.w427319 w845679 w712974 hw0 hnum w243587 w298152
      have w365541 : ∀ χ : {χ : w801563 j →+* ℂ //
          χ.comp (algebraMap k (w801563 j)) = σ ∧ χ ⟨j w425015, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ w775065.v187697 j) (pu w705934 w592866 : k[X]),
          u * aeval x w592866 = aeval x pu + aeval x w705934 * y →
          w775065.pull j χ.1 ⟨_, w542925 w592866⟩ ≠ 0 →
          w775065.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (w705934.map σ).eval (zc χ.1) * w127315 χ.1) / (w592866.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu w705934 w592866 hr w713276
        have hε := w775065.w484630 j χ h1
        have g1 := (w926297 χ h1 h2).1
        have w240261 : (w592866.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply w713276
          rw [w775065.w409045 (w775065.pull j χ) w734129 hcx hε w592866 le_rfl g1, h0,
            mul_zero]
        exact w775065.w446243 (w775065.pull j χ) w734129 hcx hε w924030 hu hr g1 w240261
      choose ii hzi w334834 hdi hwi hsum using key
      let emb : {χ : w801563 j →+* ℂ //
          χ.comp (algebraMap k (w801563 j)) = σ ∧ χ ⟨j w425015, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, w334834 χ, hdi χ⟩
      have w246726 : Function.Injective emb := by
        intro w739915 w477335 h12
        have hi : ii w739915 = ii w477335 := congrArg Sigma.fst h12
        have hz : zc w739915.1 = zc w477335.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : w127315 w739915.1 = w127315 w477335.1 := by rw [← hwi w739915, ← hwi w477335, hi, hz]
        obtain ⟨-, -, -, -, -, -, w120964, w700120, w352572⟩ := w926297 w739915.1 w739915.2.1 w739915.2.2
        obtain ⟨-, -, -, -, -, -, -, w205818, w665264⟩ := w926297 w477335.1 w477335.2.1 w477335.2.2
        have w535100 := w775065.v772921 (w775065.pull j w739915.1) (w775065.pull j w477335.1)
          (w775065.w484630 j w739915.1 w739915.2.1) (w775065.w484630 j w477335.1 w477335.2.1)
          ⟨w425015, w782749⟩ ⟨w387423, w588217⟩ (fun l => ⟨E l, w897846 l⟩) (w739915.2.2.trans w477335.2.2.symm)
          (by rw [w365541 w739915 w387423 w588217 w184345 w989692 w563522 w378662 w700120, w365541 w477335 w387423 w588217 w184345 w989692 w563522 w378662 w205818, hz, hw])
          w120964
          (fun l => by
            rw [w365541 w739915 (E l) (w897846 l) (pE l) (w770846 l) (w392112 l) (w939143 l) (w352572 l),
              w365541 w477335 (E l) (w897846 l) (pE l) (w770846 l) (w392112 l) (w939143 l) (w665264 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := w477261 f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (w618899 v.1).1 v.2
        have w573381 : v = ⟨j f, w775065.w018721 j hfo⟩ := Subtype.ext hfv.symm
        rw [w573381]
        exact w535100 ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective w246726
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (w373821.measure_zero volume)] with T hT
          exact w423081 T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := w775065.w054619 w286610 hUo w469143 w844297
      _ ≤ ∑ _i : Fin 4, v296260 pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact w775065.w161902 (w775065.w206020 Gc i z) (w775065.w737625 hz.1)
      _ = 4 * v296260 pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := w749115

end w439130.w705092.w113691
