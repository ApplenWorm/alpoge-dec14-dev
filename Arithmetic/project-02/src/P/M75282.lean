import P.M34103
import P.M09457

noncomputable section
namespace w439130.v240138.w235297
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem w048846 (hz : z ∈ w163803 W.toSubring f) : gen W.toSubring {f, z} ≤ w163803 W.toSubring f :=
  w199476.2 ⟨fun _ => w264471, by rintro _ (rfl | rfl); exacts [w433468, hz]⟩

include ν in
theorem v209447.v198511 {a : W} (c : v209447 f z b a) : ∃ r ∈ gen W.toSubring {f, z}, b.ring.valuation r = 1 ∧
    ∀ x ∈ w163803 W.toSubring f, r * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2⟩ := H.h.finite K L W H.rat f ν.tr
  set A := gen W.toSubring {f, z}
  have AB : A ≤ w163803 W.toSubring f := w048846 c.mem
  have w228282 : A ≤ b.ring.toSubring := fun x hx => w033326 ν.tr (w324472 b) (w041859 ν.tr (w324472 b) c.v099498 (AB hx))
  have sp (x) : x ∈ Submodule.span A (s : Set L) ↔ x ∈ w163803 W.toSubring f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h using Submodule.span_induction with
      | mem x h => exact h1 h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact mul_mem (AB a.2) h
    · have := h2 x h
      clear h
      induction this using Submodule.span_induction with
      | mem x h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact Submodule.smul_mem _ (⟨a, w095858 le_rfl (by simp) a.2⟩ : A) h
  let I : Ideal A := (maximalIdeal b.ring).comap (Subring.inclusion w228282)
  have hI (y : A) : y ∈ I ↔ b.ring.valuation (y : L) < 1 := b.ring.valuation_lt_one_iff ⟨y, w228282 y.2⟩
  have mul {y x : L} (hy : y ∈ A) (l : b.ring.valuation y < 1) (hx : x ∈ w163803 W.toSubring f) :
      y * x ∈ I • Submodule.span A (s : Set L) := Submodule.smul_mem_smul ((hI ⟨y, hy⟩).2 l) ((sp x).2 hx)
  obtain ⟨r, w456038, w475049⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := 1)
    (N' := Submodule.span A (s : Set L)) ⟨s, rfl⟩ le_rfl fun x hx => by
      obtain ⟨c₀, μ, hμ, u, hu, v, w573381, r, hr, rfl⟩ := c.split ν ((sp x).1 hx)
      exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨⟨_, w394308 c₀.2⟩, rfl⟩) (add_mem (add_mem
        (mul (sub_mem (w551681 (by simp)) (w394308 a.2)) c.lt hu) (mul (w551681 (by simp)) c.w457074 w573381))
        (mul (w394308 μ.2) ((w957299 (w324472 b)).2 hμ) hr))
  refine ⟨r, r.2, by simpa using b.ring.valuation.map_eq_of_sub_lt (x := 1) (by simpa using (hI _).1 w456038),
    fun x hx => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (w475049 (Submodule.smul_mem_pointwise_smul x r _ ((sp x).2 hx)))
  exact (show (y : L) = r * x from e) ▸ y.2

theorem w967793 (hf : Transcendental K f) {r : L} (w575353 : r ≠ 0)
    (h : ∀ x ∈ w163803 W.toSubring f, r * x ∈ gen W.toSubring {f, z}) : K⟮f, z⟯ = ⊤ := by
  obtain ⟨-, ⟨V, hV⟩, -, -, -, -, -, k, -⟩ := H.h.closure K L W H.rat f hf
  have le : gen W.toSubring {f, z} ≤ K⟮f, z⟯.toSubring :=
    w199476.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
  have (x) (hx : x ∈ V.V) : x ∈ K⟮f, z⟯ := by
    obtain ⟨s, h1, h2, h3⟩ := k V hV x hx
    have s0 : s ≠ 0 := fun e => by simp [e] at h2
    have : r * (s * x) / (r * s) ∈ K⟮f, z⟯ := div_mem (le (h _ h3)) (le (h _ h1))
    rwa [mul_div_mul_left _ _ w575353, mul_div_cancel_left₀ _ s0] at this
  exact eq_top_iff.2 fun x _ => (V.V.mem_or_inv_mem x).elim (this x) fun e => inv_mem_iff.1 (this _ e)

variable (f z) in
structure w647678 (R : Subring K) (G : K[X][Y]) : Prop where
  mem : G ∈ w238084 R
  monic : G.Monic
  degree : G.natDegree = finrank K⟮f⟯ L
  ker : ∀ p, aevalAeval f z p = 0 ↔ G ∣ p
  top : K⟮f, z⟯ = ⊤

theorem w293207 (hf : Transcendental K f) (hz : z ∈ w163803 W.toSubring f) (top : K⟮f, z⟯ = ⊤) :
    ∃ G, w647678 f z W.toSubring G := by
  have := w275895 hf
  let ψ : K[X] →+* K⟮f⟯ := (aeval (AdjoinSimple.gen K f)).toRingHom
  have hψ (p) : (ψ p : L) = aeval f p := (aeval_algHom_apply K⟮f⟯.val _ p).symm
  have inj : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 hf (by rw [← hψ, ← hψ, e])
  have int : IsIntegral K⟮f⟯ z := .of_finite _ _
  have val (p : K[X][Y]) : aevalAeval f z p = aeval z (p.map ψ) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, ← hψ]
  have key (i) : ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ ψ p = (minpoly K⟮f⟯ z).coeff i := by
    obtain ⟨q, w087246, w105579⟩ := hz
    have le : gen W.toSubring {f} ≤ K⟮f⟯.toSubring :=
      w199476.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
    let ι : gen W.toSubring {f} →+* K⟮f⟯ := Subring.inclusion le
    have d := Polynomial.map_dvd (algebraMap K⟮f⟯ L) (minpoly.dvd K⟮f⟯ z (p := q.map ι) (by
      rw [aeval_def, eval₂_map]; exact w105579))
    rw [Polynomial.map_map] at d
    obtain ⟨y, e⟩ := (lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map L w087246
      ((minpoly.monic int).map _) d) i
    rw [coeff_map] at e
    obtain ⟨p, p1, p2⟩ := (H.h.closure K L W H.rat f hf).2.2.2.2.2.1 (y : L) y.2
    rw [w388255, show (y : L) = _ from e, Algebra.trace_algebraMap, ← hψ, Subtype.coe_inj, nsmul_eq_mul] at p1
    have n0 : (finrank K⟮f⟯ L : K⟮f⟯) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    refine ⟨C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (by simpa using H.rat (finrank K⟮f⟯ L : ℚ)⁻¹) (p2 j)
    · rw [map_mul, ← p1]
      simp [ψ, n0]
  obtain ⟨G, e⟩ := (lifts_iff_coeff_lifts (f := ψ) _).2 fun i => (key i).imp fun _ h => h.2
  replace e : G.map ψ = minpoly K⟮f⟯ z := e
  have w097175 : G.Monic := inj.monic_map_iff.2 (e ▸ minpoly.monic int)
  refine ⟨G, w398948.2 fun i j => ?_, w097175, ?_, fun p => ?_, top⟩
  · obtain ⟨p, p1, p2⟩ := key i
    rw [← e, coeff_map] at p2
    exact inj p2 ▸ p1 j
  · rw [← natDegree_map_eq_of_injective inj, e, ← Field.primitive_element_iff_minpoly_natDegree_eq,
      ← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, top]
  · rw [val, ← map_dvd_map ψ inj w097175, e, minpoly.dvd_iff]

variable (f z b) in
structure w955881 (a : W) (G h : K[X][Y]) : Prop extends v209447 f z b a where
  eqn : w647678 f z W.toSubring G
  hmem : h ∈ w238084 W.toSubring
  hunit : b.ring.valuation (aevalAeval f z h) = 1
  denom : ∀ x ∈ w163803 W.toSubring f, aevalAeval f z h * x ∈ gen W.toSubring {f, z}

theorem w499419 (hb : b.1 ∈ w037300 W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.v807956 f = b.v807956 f → ∃ a ∈ W, b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1) :
    ∃ z a G h, w955881 f z b a G h := by
  obtain ⟨z, a, c⟩ := w638511 ν hb hr hN
  obtain ⟨r, r1, r2, w080042⟩ := c.v198511 ν
  obtain ⟨G, hG⟩ := w293207 ν.tr c.mem (w967793 ν.tr (fun e => by simp [e] at r2) w080042)
  obtain ⟨h, h1, rfl⟩ := w491206 r1
  exact ⟨z, a, G, h, c, hG, h1, r2, w080042⟩

variable {a : W} {G h : K[X][Y]} (c : w955881 f z b a G h)
include c

theorem w955881.v164908 : aevalAeval f z h ≠ 0 := fun e => by simpa [e] using c.hunit

theorem w955881.w234380 : w163803 W.toSubring f ≤ gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} := fun x hx => by
  have := mul_mem (w551681 (s := {f, z, (aevalAeval f z h)⁻¹}) (x := (aevalAeval f z h)⁻¹) (by simp))
    (w095858 le_rfl (by simp [Set.insert_subset_iff]) (c.denom x hx))
  rwa [inv_mul_cancel_left₀ c.v164908] at this

theorem w955881.w840370 (hf : Transcendental K f) {p : K[X][Y]} (hp : p ∈ w238084 W.toSubring) :
    aevalAeval f z p ∈ b.v807956 f := w041859 hf (w324472 b) c.v099498 (w048846 c.mem (w510790 hp))

theorem w955881.w624591 (hf : Transcendental K f) : gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} ≤ b.v807956 f := by
  have l := w041859 hf (w324472 b) c.v099498
  refine w199476.2 ⟨fun _ e => l (w264471 e), ?_⟩
  rintro _ (rfl | rfl | rfl)
  exacts [l w433468, l c.mem, w866426 hf (w324472 b) (c.w840370 hf c.hmem) c.hunit]

end w439130.v240138.w235297
