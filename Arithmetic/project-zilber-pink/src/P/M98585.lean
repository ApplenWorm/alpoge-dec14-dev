import P.M23159
import P.M99344
import P.M74626
import P.M24552

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w803503
open w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.v974137.T
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}

theorem w443571 {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous j) (c : ℂ) (x : ι → ℂ) : eval (fun i => c * x i) P = c ^ j * eval x P := by
  simp only [eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d k => by rw [← h.degree_eq_sum_deg_support k]; ring
theorem w242124 {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def w915273 (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem v569708 [Finite ι] (o : A ∈ T.Op) (le : A ≤ m.Γ) {y : ι → T.R} (fx : ∀ i, y i ∈ T.v062926 A) {k₀ : m.κ} (h : w915273 y (m.z k₀) F) {c}
    (k : c ∈ m.χ) : ∃ (n l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.v062926 A) ∧
      ∀ x, T.ev x ((m.v454453 c * m.z k₀) ^ n) * F x = ∑ i, a i * T.ev x (f i) := by
  let Y : ι ⊕ m.κ → T.R := Sum.elim y m.z
  have w387513 : ∀ i, Y i ∈ w409063 A := by rintro (i | i); exacts [fx i, fun g a => m.w053239 i g (le a)]
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  let 𝔞 : Ideal (MvPolynomial (ι ⊕ m.κ) ℂ) := ⟨⟨⟨{Q | ∃ P, ε Q * F = ε P}, fun ⟨a, u⟩ ⟨b, v⟩ => ⟨a + b, by
    rw [map_add, add_mul, u, v, map_add]⟩⟩, 0, by simp⟩, fun P Q ⟨a, u⟩ => ⟨P * a, by rw [smul_eq_mul, map_mul, mul_assoc, u, map_mul]⟩⟩
  obtain ⟨n, P, e⟩ : (c.prod fun i j => X (.inr i) ^ j) * X (.inr k₀) ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨x, e⟩ := m.w809121 (aeval Y) (aeval ξ) o (fun s => (Algebra.adjoin_le (S := w409063 A) (Set.range_subset_iff.2 w387513))
      ((Algebra.adjoin_range_eq_range_aeval w340002 _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ ⟨0, by
        rw [show ε (map (algebraMap w340002 ℂ) s) = 0 from _root_.funext fun x => by
          rw [w242124, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul, map_zero]⟩))
      (fun i => X (.inr i)) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X (.inr k₀) * rename .inl Q) ⟨X (.inr k₀) * rename .inl P, ?_⟩))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, w242124, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x (m.z k₀) = 0
      · simp [Y, q]
      · exact (mul_assoc _ _ _).trans (congrArg _ ((mul_comm _ _).trans (b x q)))
  refine ⟨n, _, fun i => P.coeff (P.support.equivFin.symm i), fun i => ∏ l ∈ (P.support.equivFin.symm i).1.support,
    Y l ^ (P.support.equivFin.symm i).1 l, fun i => prod_mem (S := w409063 A) fun l _ => pow_mem (w387513 l) _, fun x => ?_⟩
  rw [P.support.equivFin.symm.sum_comp fun d => P.coeff d * T.ev x (∏ l ∈ d.1.support, Y l ^ d.1 l),
    Finset.sum_coe_sort _ fun d => P.coeff d * T.ev x (∏ l ∈ d.support, Y l ^ d l)]
  have := (congrFun e x).trans ((w242124 _ P x).trans ((aeval_def _ _).trans (eval₂_eq _ _ _)))
  simpa [ε, Y, w558391.v454453, Finsupp.prod] using this
theorem w784172 [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : w954675 j F) (e : ∀ x, F x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    F x = ∑ i, a i * T.ev x ((T.w868153 (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (F x)) (∑ i, .C (a i) * (T.w868153 (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← w075451, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def w385141 (S : Subring T.R) (Z : T.R) : Submonoid T.R where
  carrier := {q | ∃ n : ℕ, ∃ r ∈ S, Z ^ n = q * r}
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  mul_mem' := fun ⟨n, r, a, u⟩ ⟨n', r', b, v⟩ => ⟨n + n', _, mul_mem a b, by rw [pow_add, u, v]; ring⟩
theorem v233583 [Finite ι] (w208129 : v132643.w329567) (w113447 : v169275.w161820 m V p) (o : A ∈ T.Op) (le : A ≤ m.Γ) (w368920 : m.w862183 V A) {y : ι → T.R}
    (fx : ∀ i, y i ∈ T.v062926 A) {k₀ : m.κ} (h : w915273 y (m.z k₀) F) (hm : w954675 0 F) (pt : ∃ x, m.w300491 V x ∧ V.valuation (T.ev x (m.z k₀)) = 1)
    (w236842 : ∀ x, m.w300491 V x → V.valuation (T.ev x (m.z k₀)) = 1 → F x ∈ V) {c} (k : c ∈ m.χ) {Z : T.R} (w517678 : T.v593690 j Z)
    (d₀ : m.z k₀ ∈ w385141 (m.A V ⊤) Z) (d₁ : m.v454453 c ∈ w385141 (m.A V ⊤) Z) : ∃ (n r : ℕ) (a : Fin r → V) (b : Fin r → T.R),
      (∀ i, b i ∈ m.B V A ∧ T.v593690 (j * n) (b i)) ∧ ∀ x, T.ev x Z ^ n * F x = ∑ i, (a i).1 * T.ev x (b i) := by
  obtain ⟨n, r, c', f, fx, e⟩ := v569708 o le fx h k
  obtain ⟨N, r, c', f, e'⟩ := w208129 T m V p w113447 A o le w368920 _ (m.w643224 V k₀) pt r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.w321603 i.1 _ (pow_mem (mul_mem (m.w583846 V (K := ⊤) c) (m.w643224 V k₀)) n)) (w236842 x i z)) c k
  obtain ⟨n', s, q, u⟩ := mul_mem (pow_mem d₁ N) (pow_mem (mul_mem d₁ d₀) n)
  exact ⟨n', r, c', fun i => (T.w868153 (s * f i)).coeff (j * n'), fun i => ⟨w064678 (mul_mem (m.w152723 le q) (f i).2) _, w279595 _ _⟩,
    w784172 (F := fun x => T.ev x Z ^ n' * F x) (fun t x => by simp only [w517678 t x, hm t x]; ring) fun x => by
      simp only [map_mul, mul_left_comm _ (T.ev x s)]
      rw [← Finset.mul_sum, ← e', ← e, ← map_pow, u, map_mul, map_mul, map_pow]; ring⟩

theorem w793839 (hp : p.Prime) (lt : V.valuation p < 1) {N : ℕ} (n : ¬ p ∣ N) : V.valuation N = 1 :=
  (w626910 V (natCast_mem V N)).2 fun z => by
    obtain ⟨P, i, k⟩ := v903378 (Int.castRingHom ℂ) V fun a => by simp
    obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 n)
    exact i.ne_top (P.eq_top_iff_one.2 (s ▸ add_mem (P.mul_mem_left _ ((k _).2 (by simpa))) (P.mul_mem_left _ ((k _).2 (by simpa)))))
theorem w711037 [Finite ι] (a : ι → w340002) : w274932 fun _ V => ∀ i, (a i).1 ∈ V := by
  have : Algebra.IsAlgebraic ℤ w340002 := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨d, d0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Set.finite_range a).toFinset
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p hp n V l i => ?_⟩
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((((h (a i) (by simp)).smul d.sign).map
    w340002.val.toRingHom.toIntAlgHom).tower_top (A := V))
  have := (V.valuation_le_one_iff _).2 w.2
  rwa [show (w : ℂ) = d.natAbs * (a i).1 from e.trans (by rw [smul_smul, Int.sign_mul_self_eq_natAbs]; simp), map_mul, w793839 hp l n, one_mul,
    V.valuation_le_one_iff] at this
def w938593 (m : T.w558391) (V : ValuationSubring ℂ) : Prop := ∀ k, m.z k ≠ 0 → ∃ x, m.w300491 V x ∧ V.valuation (T.ev x (m.z k)) = 1
theorem w978769 (m : T.w558391) (x₀ : T.X) : w274932 fun _ V => w938593 m V := by
  have : IsAlgClosed w340002 := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨c, hc, n⟩ := ((m.w715738 _).1 ⟨x₀, rfl⟩).1
  have : ∀ k, ∃ w : m.κ → w340002, m.z k ≠ 0 → (∀ i, i = k ∨ i ∈ c.support → w i ≠ 0) ∧ ∃ x, (fun i => (w i).1) = fun i => T.ev x (m.z i) :=
    fun k => by
      by_cases z : m.z k = 0
      · exact ⟨0, fun a => (a z).elim⟩
      have : X k * ∏ i ∈ c.support, X i ∉ (RingHom.ker (aeval (R := w340002) m.z)).radical := by
        rw [(RingHom.ker_isPrime _).radical, RingHom.mem_ker, map_mul, map_prod]
        exact mul_ne_zero (by simpa) (Finset.prod_ne_zero_iff.2 fun i a q => n i a (by rw [aeval_X] at q; rw [q, map_zero]))
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := w340002), mem_vanishingIdeal_iff] at this
      push Not at this
      obtain ⟨w, a, b⟩ := this
      simp only [map_mul, map_prod, aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at b
      exact ⟨w, fun _ => ⟨fun i q => q.elim (· ▸ b.1) (b.2 i), (m.w715738 _).2 ⟨⟨c, hc, fun i q => by simpa using b.2 i q⟩, fun P q =>
        (comp_aeval_apply w (Algebra.ofId w340002 ℂ) P).symm.trans (by rw [a P q, map_zero])⟩⟩⟩
  choose w h using this
  obtain ⟨N, n0, a⟩ := w711037 (Sum.elim w.uncurry fun i => (w.uncurry i)⁻¹)
  refine ⟨N, n0, fun p hp n V l k z => ?_⟩
  obtain ⟨b, x, e⟩ := h k z
  have u : ∀ i, i = k ∨ i ∈ c.support → V.valuation (T.ev x (m.z i)) = 1 := fun i q => congrFun e i ▸
    (w626910 V (a p hp n V l (.inl (k, i)))).2 fun r => ((v599491 V).1 r).elim (fun s => b i q (by simpa using s)) fun s =>
      s (by simpa using a p hp n V l (.inr (k, i)))
  exact ⟨x, ⟨fun i => congrFun e i ▸ a p hp n V l (.inl (k, i)), c, hc, by
    simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow]
    exact Finset.prod_eq_one fun i q => by rw [u i (.inr q), one_pow]⟩, u k (.inl rfl)⟩
theorem w348610 (w733006 : v169275.w211167) (w113447 : v169275.w161820 m V p) {f : T.R} (a : f ∈ m.B V A) (h : ∀ w, m.v878938 V w → w.valuation (T.ι f) < 1) :
    ∃ n : ℕ, ∃ g ∈ m.B V A, p * g = f ^ n ∧ ∀ j, T.v593690 j f → T.v593690 (j * n) g := by
  have k := (w733006 T m V p w113447).2.1
  obtain ⟨n, e⟩ := (k f).2.2 (m.w708764.1 a).2
  have q : p * (algebraMap w340002 T.R (p : w340002)⁻¹ * f ^ n) = f ^ n := by
    rw [← mul_assoc, ← map_natCast (algebraMap w340002 T.R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 w113447.1.ne_zero), map_one, one_mul]
  refine ⟨n, _, m.w708764.2 ⟨mul_mem (s := w409063 A) ((w409063 A).algebraMap_mem _) (pow_mem (m.w708764.1 a).1 n), (k _).2.1 fun w u => ?_⟩, q,
    fun j d => by simpa using w288762 (w185959 _) (w524589 d n)⟩
  have := e w u (h w u)
  rw [← map_pow, ← map_pow, ← q, map_mul, map_mul, map_natCast] at this
  exact (w.valuation_le_one_iff _).1 (le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm) (by simp [zero_lt_iff, w113447.1.ne_zero]))

theorem w351412 (hp : p.Prime) (lt : V.valuation p < 1) {a : ℂ} (h : a ∈ V) (k : V.valuation (a ^ p - a) < 1) :
    ∃ z : ℤ, V.valuation (a - z) < 1 := by
  have := Fact.mk hp
  have r : ∀ b : V, V.valuation b < 1 ↔ IsLocalRing.residue V b = 0 := fun b => by
    rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  have : CharP (IsLocalRing.ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (r p).1 lt)
  obtain ⟨z, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := IsLocalRing.residue V ⟨a, h⟩)).2
    (by rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact (r _).1 k))
  exact ⟨z, (r (⟨a, h⟩ - z)).2 (by rw [map_sub, map_intCast, e, sub_self])⟩
theorem w307835 {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {σ : ℂ ≃+* ℂ} (p0 : p ≠ 0) (c : w145145 p V)
    (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V) (i : w231743 V σ) : ∀ a ∈ K, σ a = a := by
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ V → ∃ w ∈ V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a u v => ⟨_, (V.valuation_le_one_iff _).1 (i a v
        ((Algebra.IsAlgebraic.isAlgebraic (⟨a, u⟩ : K)).algHom K.val)).le, by simp⟩
    | succ n r =>
      intro a u v
      obtain ⟨z, e⟩ := h a u v
      obtain ⟨w, b, q⟩ := r _ (div_mem (sub_mem u (intCast_mem K z)) (natCast_mem K p)) e
      refine ⟨w, b, ?_⟩
      rw [pow_succ', mul_assoc, ← q, map_div₀, map_sub, map_natCast, map_intCast]; field_simp; ring
  have k : ∀ a ∈ K, a ∈ V → σ a = a := fun a u v => by
    obtain ⟨w, b, q⟩ := k 0 a u v
    have : (⟨w, b⟩ : V) = 0 := c.toIsHausdorff.haus _ fun n => by
      obtain ⟨w', b', q'⟩ := k n a u v
      rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
      exact ⟨⟨w', b'⟩, Subtype.ext (by simpa using q.symm.trans q')⟩
    simpa [show w = 0 from congrArg Subtype.val this, sub_eq_zero] using q
  exact fun a u => (V.mem_or_inv_mem a).elim (k a u) fun v => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem u) v))
theorem v163401 {v : w933418.v921748 p} (h : w933418.w403576 v) (b : ℂ) : ∃ c : w340002, v.V.valuation (b - c) < 1 := by
  obtain ⟨u, ⟨_, J, w513829⟩, e⟩ := h
  obtain ⟨y, c⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (J b) one_pos
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y
  obtain ⟨P, hP⟩ : ∃ P, P = minpoly ℚ_[p] y := ⟨_, rfl⟩
  obtain ⟨a, q⟩ := (DenseRange.piMap fun _ : Fin P.natDegree => Padic.denseRange_ratCast p).exists_mem_open
    (isOpen_lt (f := fun a => ‖y ^ P.natDegree + ∑ l, a l • y ^ l.1‖) (by fun_prop) (continuous_const (y := (1 : ℝ))))
    ⟨fun l => P.coeff l, by
      have := minpoly.aeval ℚ_[p] y
      rw [← hP, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (hP ▸ minpoly.monic i : P.Monic).coeff_natDegree, one_smul,
        add_comm, Finset.sum_range] at this
      simp [this]⟩
  let Q : Polynomial ℚ := .X ^ P.natDegree + ∑ l, .C (a l) * .X ^ l.1
  have w097175 : Q.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have : ‖((Q.aroots (PadicAlgCl p)).map (y - ·)).prod‖ < 1 := by
    rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (w097175.map _), Polynomial.eval_map_algebraMap]
    simpa [Q, Algebra.smul_def] using q
  obtain ⟨r, hr, k⟩ : ∃ r ∈ Q.aroots (PadicAlgCl p), ‖y - r‖ < 1 := by_contra fun n => this.not_ge (Multiset.prod_induction (1 ≤ ‖·‖) _
    (fun a b s t => by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le s t) norm_one.ge fun a s => by
      obtain ⟨r, s', rfl⟩ := Multiset.mem_map.1 s
      exact le_of_not_gt fun t => n ⟨r, s', t⟩)
  let g : PadicAlgCl p →+* ℂ := J.symm.toRingHom.comp (algebraMap _ ℂ_[p])
  refine ⟨⟨g r, mem_algebraicClosure_iff.2 (IsAlgebraic.algHom g.toRatAlgHom ⟨Q, w097175.ne_zero, (Polynomial.mem_aroots.1 hr).2⟩)⟩,
    (v599491 _).2 ((eq_or_ne _ _).imp_right fun n z => ?_)⟩
  have : ‖J (b - g r)‖ < 1 := by
    rw [map_sub, show J (g r) = r from J.apply_symm_apply _, ← sub_add_sub_cancel _ (y : ℂ_[p])]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (dist_eq_norm (J b) _ ▸ c) (by
      rwa [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub] at k))
  rw [e, w513829, map_inv₀, norm_inv] at z
  exact z.not_gt ((one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero J).2 n))).2 this)

end w581521.w167885.w803503
