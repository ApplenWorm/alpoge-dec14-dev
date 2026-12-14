import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w934757
open MvPolynomial Set
open Filter hiding map map_map map_id map_injective
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R]

def v869863 (k : Type) [Field k] : Filter (Subring k) := ⨅ a : k, 𝓟 {O | a ∈ O}
theorem w047497 (a : k) : ∀ᶠ O in v869863 k, a ∈ O := mem_iInf_of_mem a (mem_principal_self _)
theorem w604303 {s : Set R} {f : R} (h : f ∈ adjoin k s) : ∀ᶠ O : Subring k in v869863 k, f ∈ adjoin O s := by
  induction h using Algebra.adjoin_induction with
  | mem x u => exact .of_forall fun _ => subset_adjoin u
  | algebraMap r => exact (w047497 r).mono fun O u => (adjoin O s).algebraMap_mem ⟨r, u⟩
  | add _ _ _ _ a b => exact (a.and b).mono fun _ u => add_mem u.1 u.2
  | mul _ _ _ _ a b => exact (a.and b).mono fun _ u => mul_mem u.1 u.2
theorem w750255 {O : Subring k} {s : Set R} {f : R} (h : f ∈ adjoin O s) : f ∈ adjoin k s := by
  induction h using Algebra.adjoin_induction with
  | mem x u => exact subset_adjoin u
  | algebraMap r => exact (adjoin k s).algebraMap_mem r.1
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
theorem w366281 (P : MvPolynomial κ k) : ∀ᶠ O : Subring k in v869863 k, ∃ Q, map O.subtype Q = P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact (w047497 c).mono fun O u => ⟨C ⟨c, u⟩, map_C _ _⟩
  | add _ _ a b => exact (a.and b).mono fun _ ⟨⟨p, u⟩, q, v⟩ => ⟨p + q, by rw [map_add, u, v]⟩
  | mul_X _ i a => exact a.mono fun _ ⟨p, u⟩ => ⟨p * X i, by rw [map_mul, u, map_X]⟩
theorem w035681 {s : Set R} (P : Polynomial (adjoin k s)) (m : P.Monic) : ∀ᶠ O : Subring k in v869863 k, ∀ A : Subring R,
    (∀ f ∈ adjoin O s, f ∈ A) → ∃ Q : Polynomial A, Q.map (algebraMap _ R) = P.map (algebraMap _ R) ∧ Q.Monic :=
  ((eventually_all_finset P.support).2 fun i _ => w604303 (P.coeff i).2).mono fun O u A l =>
    (Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
      rw [Polynomial.coeff_map]
      by_cases h : i ∈ P.support
      exacts [⟨⟨_, l _ (u i h)⟩, Eq.trans (b := (P.coeff i).1) rfl rfl⟩,
        ⟨0, by rw [Polynomial.notMem_support_iff.1 h, map_zero, map_zero]⟩]) (m.map _)).imp fun _ a => ⟨a.1, a.2.2⟩
theorem w182879 {s : Set R} {f : R} (h : IsIntegral (adjoin k s) f) : ∀ᶠ O : Subring k in v869863 k, ∀ A : Subring R,
    (∀ f ∈ adjoin O s, f ∈ A) → IsIntegral A f :=
  let ⟨P, m, e⟩ := h
  (w035681 P m).mono fun _ u A l => (u A l).imp fun Q a => ⟨a.2, by rw [← Polynomial.eval_map, a.1, Polynomial.eval_map, e]⟩
theorem w194048 {P : Subring k → Prop} (h : ∀ᶠ O in v869863 k, P O) : ∃ E : Finset k, ∀ O, (∀ a ∈ E, a ∈ O) → P O := by
  obtain ⟨E, u⟩ := (mem_iInf_finite _).1 h
  rw [iInf_principal_finset] at u
  exact ⟨E, fun O v => u (mem_iInter₂.2 v)⟩
theorem v925346 {O : Type} [CommRing O] (d : κ →₀ ℕ) : (0 : MvPolynomial κ O).coeff d = 0 := by simp
theorem w191094 (O : Subring k) (z : κ → R) (f : MvPolynomial κ O) : aeval z (map O.subtype f) = aeval z f :=
  aeval_map_algebraMap k z f
theorem w471619 {O : Type} [CommRing O] [Algebra O R] {z : κ → R} {a : R} :
    a ∈ adjoin O (range z) ↔ ∃ f : MvPolynomial κ O, aeval z f = a := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  rfl
theorem w366464 {O : Type} [CommRing O] [Algebra O R] (z : κ → R) (S : Set (κ →₀ ℕ)) {a : R} :
    a ∈ Submodule.span O ((fun d => d.prod fun i n => z i ^ n) '' S) ↔
      ∃ f : MvPolynomial κ O, (∀ d ∉ S, f.coeff d = 0) ∧ aeval z f = a := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨d, u, rfl⟩ := u
      exact ⟨monomial d 1, fun c n => by rw [coeff_monomial, if_neg fun e : d = c => n (e ▸ u)], by simp [aeval_monomial]⟩
    | zero => exact ⟨0, fun _ _ => v925346 _, map_zero _⟩
    | add _ _ _ _ a b =>
      obtain ⟨f, f1, rfl⟩ := a
      obtain ⟨g, g1, rfl⟩ := b
      exact ⟨f + g, fun d n => by simp [f1 d n, g1 d n], map_add _ _ _⟩
    | smul c _ _ a =>
      obtain ⟨f, f1, rfl⟩ := a
      exact ⟨c • f, fun d n => by simp [f1 d n], map_smul _ _ _⟩
  rintro ⟨f, h, rfl⟩
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun d u => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, by_contra fun n => mem_support_iff.1 u (h d n), rfl⟩)

variable [Finite κ]
theorem v609327 (I : Ideal (MvPolynomial κ k)) : ∃ (S : Set (κ →₀ ℕ)) (ι : Type) (_ : Finite ι) (g : ι → I),
    (∀ f ∈ I, (∀ d ∉ S, f.coeff d = 0) → f = 0) ∧ ∀ᶠ O : Subring k in v869863 k, ∃ b : ι → MvPolynomial κ O,
      (∀ i, map O.subtype (b i) = g i) ∧ ∀ f, ∃ q ∈ Ideal.span (range b), ∀ d ∉ S, (f - q).coeff d = 0 := by
  cases exists_wellFoundedGT κ
  have m : MonomialOrder κ := MonomialOrder.lex
  let L := fun d => ∃ f : I, m.Monic f.1 ∧ m.degree f.1 = d
  choose g g1 g2 using fun d : {d | Minimal L d} => d.2.1
  have := (WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain L)).to_subtype
  refine ⟨{d | ¬ L d}, _, this, g, fun f u v => by_contra fun n => ?_,
    (eventually_all.2 fun i => w366281 (g i).1).mono fun O h => ?_⟩
  · have c := m.leadingCoeff_ne_zero_iff.2 n
    have e : m.degree (C (m.leadingCoeff f)⁻¹ * f) = m.degree f := by
      rw [m.degree_mul (C_ne_zero.2 (inv_ne_zero c)) n, m.degree_C, zero_add]
    exact c (v _ (not_not.2 ⟨⟨_, I.mul_mem_left _ u⟩, by simp [MonomialOrder.Monic, c], e⟩))
  choose b hb using h
  have d : ∀ i, m.degree (b i) = m.degree (g i).1 := fun i => by
    rw [← hb i, MonomialOrder.degree, MonomialOrder.degree, support_map_of_injective _ O.subtype_injective]
  refine ⟨b, hb, fun f => ?_⟩
  obtain ⟨q, r, rfl, -, h⟩ := m.div (b := b) (fun i => by
    rw [show m.leadingCoeff (b i) = 1 from O.subtype_injective (by
      rw [MonomialOrder.leadingCoeff, ← coeff_map, hb, d]
      exact g1 i)]
    exact isUnit_one) f
  refine ⟨Finsupp.linearCombination _ b q, (Finsupp.range_linearCombination _).le ⟨q, rfl⟩, fun c u => by_contra fun n => ?_⟩
  obtain ⟨a, a1, a2⟩ := exists_minimal_le_of_wellFoundedLT L c (not_not.1 u)
  exact h c (mem_support_iff.2 (by rwa [add_sub_cancel_left] at n)) ⟨a, a2⟩ (((d _).trans (g2 _)).trans_le a1)
theorem v989340 (z : κ → R) {D : R} (hD : D ∈ adjoin k (range z)) : ∃ S : Set R, LinearIndepOn k id S ∧
    (∀ c ∈ adjoin k (range z), D * c ∈ Submodule.span k S → D * c = 0) ∧ ∀ᶠ O : Subring k in v869863 k,
      S ⊆ adjoin O (range z) ∧ ∀ a ∈ adjoin O (range z), ∃ c ∈ adjoin O (range z), a - D * c ∈ Submodule.span O S := by
  classical
  obtain ⟨D, rfl⟩ := w471619.1 hD
  obtain ⟨S, ι, _, g, h1, h2⟩ := v609327 (Ideal.span {D} ⊔ RingHom.ker (aeval (R := k) z))
  choose c b hb e using fun i => Ideal.mem_span_singleton_sup.1 (g i).2
  refine ⟨(fun d => d.prod fun i n => z i ^ n) '' S, (linearIndepOn_iff'.2 fun t a u v i w => ?_).id_image, fun c u v => ?_,
    (h2.and (eventually_all.2 fun i => w604303 ((w471619 (z := z)).2 ⟨c i, rfl⟩))).mono fun O ⟨⟨b', w747348, w583709⟩, h⟩ =>
      ⟨forall_mem_image.2 fun d _ => prod_mem (S := adjoin O (range z)) fun i _ =>
        pow_mem (subset_adjoin (mem_range_self i)) _, fun a u => ?_⟩⟩
  · have := h1 (∑ d ∈ t, monomial d (a d)) (Ideal.mem_sup_right (by
      simpa [RingHom.mem_ker, aeval_monomial, Algebra.smul_def] using v)) fun d n => by
        simp [coeff_sum, coeff_monomial, show d ∉ t from fun x => n (u x)]
    simpa [coeff_sum, coeff_monomial, w] using congrArg (fun f : MvPolynomial κ k => f.coeff i) this
  · obtain ⟨c, rfl⟩ := w471619.1 u
    obtain ⟨f, f1, f2⟩ := (w366464 z S).1 v
    rw [← f2, h1 f (Ideal.mem_span_singleton_sup.2 ⟨c, f - c * D, by simp [RingHom.mem_ker, f2, mul_comm], by ring⟩) f1,
      map_zero]
  obtain ⟨f, rfl⟩ := w471619.1 u
  obtain ⟨q, w087246, w105579⟩ := w583709 f
  obtain ⟨c', c1, c2⟩ : ∃ c' ∈ adjoin O (range z), aeval z q = aeval z D * c' := by
    clear w105579
    induction w087246 using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨i, rfl⟩ := u
      exact ⟨_, h i, by rw [← w191094, w747348, ← e i, map_add, RingHom.mem_ker.1 (hb i), add_zero, map_mul, mul_comm]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨x, x1, w838305⟩ := a
      obtain ⟨y, w223984, y2⟩ := b
      exact ⟨_, add_mem x1 w223984, by rw [map_add, w838305, y2, mul_add]⟩
    | smul a _ _ b =>
      obtain ⟨x, x1, w838305⟩ := b
      exact ⟨_, mul_mem (w471619.2 ⟨a, rfl⟩) x1, by rw [smul_eq_mul, map_mul, w838305, mul_left_comm]⟩
  exact ⟨c', c1, (w366464 z S).2 ⟨f - q, w105579, by rw [map_sub, c2]⟩⟩
theorem v675756 [IsDomain R] (z : κ → R) {D : R} (hD : D ∈ adjoin k (range z)) (w109557 : D ≠ 0) : ∀ᶠ O : Subring k in v869863 k,
    ∀ 𝔪 : Ideal O, ∀ a ∈ adjoin O (range z), D * a ∈ 𝔪 • (adjoin O (range z)).toSubmodule →
      a ∈ 𝔪 • (adjoin O (range z)).toSubmodule := by
  obtain ⟨S, -, h1, h2⟩ := v989340 z hD
  refine h2.mono fun O h 𝔪 a u v => ?_
  obtain ⟨c, c1, c2⟩ := Submodule.smul_induction_on
    (p := fun e => ∃ c ∈ 𝔪 • (adjoin O (range z)).toSubmodule, e - D * c ∈ Submodule.span O S) v
    (fun r a n b => (h.2 n b).elim fun c w => ⟨_, Submodule.smul_mem_smul a w.1, by
      rw [mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ w.2⟩)
    fun x y ⟨c, c1, c2⟩ ⟨d, d1, d2⟩ => ⟨_, add_mem c1 d1, by rw [mul_add, add_sub_add_comm]; exact add_mem c2 d2⟩
  rw [← mul_sub] at c2
  rw [sub_eq_zero.1 ((mul_eq_zero_iff_left w109557).1 (h1 _ (w750255 (sub_mem u (Submodule.smul_le_right c1)))
    (Submodule.span_subset_span O k S c2)))]
  exact c1

variable [IsAlgClosed k]
theorem w814753 {ι : Type} (E : ι → MvPolynomial κ k) (h : ∀ w, ∃ i, eval w (E i) ≠ 0) : ∀ᶠ O : Subring k in v869863 k,
    ∀ E' : ι → MvPolynomial κ O, (∀ i, map O.subtype (E' i) = E i) → ∀ (F : Type) [CommRing F] [Nontrivial F]
      (φ : O →+* F) (w : κ → F), ∃ i, eval₂Hom φ w (E' i) ≠ 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 ((Ideal.eq_top_iff_one (Ideal.span (range E))).1
    (Ideal.radical_eq_top.1 (by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      exact eq_top_iff.2 fun _ _ w u => (h w).elim fun i n => (n (u _ (Ideal.subset_span ⟨i, rfl⟩))).elim)))
  refine ((eventually_all_finset c.support).2 fun i _ => w366281 (c i)).mono fun O u E' e F _ _ φ w => by_contra fun n => ?_
  choose! c' hc' using u
  have := congrArg (eval₂Hom φ w) (show ∑ i ∈ c.support, c' i * E' i = 1 from map_injective _ O.subtype_injective (by
    rw [map_one, ← hc, map_sum]
    exact Finset.sum_congr rfl fun i v => by rw [map_mul, hc' i v, e]))
  rw [map_one, map_sum] at this
  exact zero_ne_one ((Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans
    (mul_eq_zero_of_right _ (by_contra fun z => n ⟨i, z⟩))).symm.trans this)
omit [Finite κ] in
theorem small {F : Type} [Field F] {a b : MvPolynomial κ F} (n : a * b ≠ 0) :
    ¬ IsUnit b ↔ a.totalDegree < (a * b).totalDegree := by
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul n) (right_ne_zero_of_mul n), lt_add_iff_pos_right, pos_iff_ne_zero,
    isUnit_iff_totalDegree_of_isReduced]
  exact not_congr (and_iff_right_of_imp fun z => Ne.isUnit fun e => right_ne_zero_of_mul n (by
    rw [totalDegree_eq_zero_iff_eq_C.1 z, e, C_0]))
theorem w403806 {μ : MvPolynomial κ k} (h : Irreducible μ) : ∀ᶠ O : Subring k in v869863 k, ∃ ν : MvPolynomial κ O,
    map O.subtype ν = μ ∧ ∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν) := by
  classical
  let T := {d : κ →₀ ℕ | d.degree < μ.totalDegree}
  have := (Finsupp.finite_of_degree_lt (σ := κ) μ.totalDegree).fintype
  obtain ⟨G, w586492⟩ : ∃ G : ∀ (A : Type) [CommRing A], (T → A) → MvPolynomial κ A,
    ∀ (A : Type) [CommRing A] c, G A c = ∑ d : T, monomial d.1 (c d) := ⟨_, fun _ _ _ => rfl⟩
  have n0 : 0 < μ.totalDegree := by simpa using (small (a := 1) (by simpa using h.ne_zero)).1 h.not_isUnit
  have g1 : ∀ (A : Type) [CommRing A] c d, (G A c).coeff d = if u : d ∈ T then c ⟨d, u⟩ else 0 := fun A _ c d => by
    rw [w586492, coeff_sum]
    split_ifs with u
    · rw [Fintype.sum_eq_single (⟨d, u⟩ : T) fun b n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)],
        coeff_monomial, if_pos rfl]
    · exact Finset.sum_eq_zero fun b _ => by rw [coeff_monomial, if_neg fun e : b.1 = d => u (e ▸ b.2)]
  have g2 : ∀ c, (G k c).totalDegree < μ.totalDegree := fun c => (Finset.sup_lt_iff n0).2 fun d u =>
    by_contra fun n => mem_support_iff.1 u ((g1 k c d).trans (dif_neg n))
  have w731638 : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : MvPolynomial (T ⊕ T) A →+* B) (ν : MvPolynomial κ A) d,
      ψ ((G _ (fun d => X (Sum.inl d)) * G _ (fun d => X (Sum.inr d)) - map C ν).coeff d) =
        (G _ (fun d => ψ (X (Sum.inl d))) * G _ (fun d => ψ (X (Sum.inr d))) - map (ψ.comp C) ν).coeff d :=
    fun A B _ _ ψ ν d => by
      rw [← coeff_map]
      simp only [w586492, map_sub, map_mul, map_sum, map_monomial, MvPolynomial.map_map]
  obtain ⟨d, d1, d2⟩ := Finset.exists_mem_eq_sup μ.support (support_nonempty.2 h.ne_zero) fun s => s.sum fun _ e => e
  refine (((w366281 μ).and (w047497 (μ.coeff d)⁻¹)).and (w814753 (fun d => (G _ (fun d => X (Sum.inl d)) *
    G _ (fun d => X (Sum.inr d)) - map (C (σ := T ⊕ T)) μ).coeff d) fun w => by_contra fun n => ?_)).mono
      fun O ⟨⟨⟨ν, e⟩, i⟩, u⟩ => ⟨ν, e, fun F _ φ => ?_⟩
  · have e := sub_eq_zero.1 (MvPolynomial.ext _ 0 fun d => (w731638 _ _ (eval w) μ d).symm.trans (by_contra fun z => n ⟨d, z⟩))
    rw [show (eval w).comp C = RingHom.id k from RingHom.ext fun _ => eval_C _, MvPolynomial.map_id] at e
    exact (h.isUnit_or_isUnit e.symm).elim
      ((small (((mul_comm _ _).trans e).trans_ne h.ne_zero)).2 (by rw [mul_comm, e]; exact g2 _))
      ((small (e.trans_ne h.ne_zero)).2 (by rw [e]; exact g2 _))
  have c0 : (map φ ν).coeff d ≠ 0 := by
    rw [coeff_map]
    refine left_ne_zero_of_mul_eq_one (b := φ ⟨_, i⟩) ?_
    rw [← map_mul, show ν.coeff d * ⟨_, i⟩ = 1 from O.subtype_injective (by
      rw [map_mul, ← coeff_map, e]; exact mul_inv_cancel₀ (mem_support_iff.1 d1)), map_one]
  have c1 : (map φ ν).totalDegree = μ.totalDegree := le_antisymm (Finset.sup_mono ((support_map_subset _ _).trans (by
    rw [← e, support_map_of_injective _ O.subtype_injective]))) (d2.trans_le (le_totalDegree (mem_support_iff.2 c0)))
  refine ⟨fun z => n0.ne' (c1.symm.trans (isUnit_iff_totalDegree_of_isReduced.1 z).2), fun a b f => by_contra fun n => ?_⟩
  have w085608 : a * b ≠ 0 := fun z => c0 (by rw [f, z, v925346])
  have w969539 : ∀ a : MvPolynomial κ F, a.totalDegree < (map φ ν).totalDegree → G F (fun d => a.coeff d) = a := fun a l =>
    MvPolynomial.ext _ _ fun d => (g1 F _ d).trans (by
      split_ifs with v
      exacts [rfl, (coeff_eq_zero_of_totalDegree_lt ((l.trans_eq c1).trans_le (not_lt.1 v))).symm])
  obtain ⟨j, hj⟩ := u (fun d => (G _ (fun d => X (Sum.inl d)) * G _ (fun d => X (Sum.inr d)) - map (C (σ := T ⊕ T)) ν).coeff d)
    (fun d => by simp only [w731638, map_X, map_comp_C, ← MvPolynomial.map_map, e]) F φ
    (Sum.elim (fun d => a.coeff d) fun d => b.coeff d)
  refine hj ?_
  simp only [w731638, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, eval₂Hom_comp_C]
  rw [w969539 a (f ▸ (small w085608).1 (not_or.1 n).2), w969539 b (by
    rw [f, mul_comm]; exact (small (mul_comm a b ▸ w085608)).1 (not_or.1 n).1), f, sub_self, v925346]

end w581521.w934757
