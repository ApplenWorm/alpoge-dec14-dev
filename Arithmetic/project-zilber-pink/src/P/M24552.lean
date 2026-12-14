import P.M89826
import P.M75394

set_option autoImplicit false
noncomputable section
namespace w581521.w397618.w534253.w558391
open Polynomial w581521.v974137.T
variable {T : w534253} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.w558391} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem w891931 {c : w340002} (h : V.valuation (c : ℂ) < 1) (a : m.A V K) (e : a.1 = algebraMap w340002 T.R c) : a ∈ m.v657442 V K :=
  Ideal.subset_span ⟨c, h, e⟩
theorem w064678 (h : f ∈ m.B V A) (j : ℕ) : (T.w868153 f).coeff j ∈ m.B V A := by
  refine m.w708764.2 ⟨w890897 (m.w708764.1 h).1 j, ?_⟩
  letI := Polynomial.algebra (m.A V ⊤) T.R
  refine isIntegral_iff_isIntegral_coeff.1 (isIntegral_trans (A := integralClosure (m.A V ⊤)[X] T.R[X]) _
    ((m.w708764.1 h).2.map_of_comp_eq (((T.w868153 : T.R →+* T.R[X]).comp (m.A V ⊤).subtype).codRestrict _ fun a => ?_) (T.w868153 : T.R →+* T.R[X]) rfl)) j
  exact isIntegral_iff_isIntegral_coeff.2 fun n => isIntegral_algebraMap (x := (⟨_, m.w022803 a.2 n⟩ : m.A V ⊤))
theorem w578265 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∃ y : Ideal (m.B V A), y.IsPrime ∧ ∀ b, b ∈ y ↔ V.valuation (T.ev x b.1) < 1 :=
  v903378 ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype) V fun b => m.w082776 (T.ev x : T.R →+* ℂ) V (m.w321603 h) (m.w708764.1 b.2).2
namespace v878938
variable (u : m.v878938 V w)
include u
theorem int (i : IsIntegral (m.A V ⊤) f) : T.ι f ∈ w := m.w082776 T.ι w (fun a h => (u ⟨a, h⟩).1) i
theorem v791575 {a : m.A V ⊤} (h : a ∉ m.v657442 V ⊤) : w.valuation (T.ι a.1) = 1 := (w626910 w (u a).1).2 (mt (u a).2.1 h)
theorem w220534 (c : w340002) : T.ι (algebraMap w340002 T.R c) ∈ w ↔ (c : ℂ) ∈ V := by
  refine ⟨fun h => by_contra fun n => ?_, fun h => (u ⟨_, m.w320738 h⟩).1⟩
  have l : V.valuation ((c⁻¹ : w340002) : ℂ) < 1 := (v599491 V).2 (.inr (by simpa using n))
  have := (v599491 w).1 ((u ⟨_, m.w320738 ((V.valuation_le_one_iff _).1 l.le)⟩).2.2 (w891931 l _ rfl))
  rw [← RingHom.comp_apply, map_eq_zero, map_inv₀, inv_inv, inv_eq_zero] at this
  exact this.elim (fun z => n (by simp [z])) fun z => z h
theorem w246155 (c : w340002) : w.valuation (T.ι (algebraMap w340002 T.R c)) < 1 ↔ V.valuation (c : ℂ) < 1 := by
  rw [v599491, v599491, ← RingHom.comp_apply, map_eq_zero, ← map_inv₀, RingHom.comp_apply, u.w220534]; simp
theorem v663963 (a : g ∈ m.Γ) : m.v878938 V (w.comap (T.ext (T.ρ g).toRingEquiv).toRingHom) := fun b => by
  rw [w308652, ValuationSubring.mem_comap, show (T.ext (T.ρ g).toRingEquiv).toRingHom (T.ι b.1) = T.ι b.1 from
    (w584038 _ _).trans (congrArg T.ι (m.w887954 b.2 g a))]
  exact u b
theorem w481399 (A : Subgroup T.G) : ∃ q : Ideal (m.B V A), q.IsPrime ∧ ∀ b, b ∈ q ↔ w.valuation (T.ι b.1) < 1 :=
  v903378 (T.ι.comp (m.B V A).subtype) w fun b => u.int (m.w708764.1 b.2).2
end v878938

namespace w767388
variable (h : m.w767388 V K π s p)
include h
theorem v046139 (a : f ∈ T.v062926 m.Γ) : ∃ (c : w340002) (b : m.A V ⊤), b ∉ m.v657442 V ⊤ ∧ f = c • b.1 := by
  obtain ⟨S, li, e⟩ := h.w187008
  replace e := e ⊤ le_top
  have k : ∀ b ∈ m.A V ⊤, b ∈ Submodule.span w340002 S := fun b r => Submodule.span_induction (p := fun b _ => b ∈ Submodule.span w340002 S)
    (fun _ => (Submodule.subset_span ·)) (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact (Algebra.smul_def c x).subst (motive := (· ∈ _)) (Submodule.smul_mem _ c r)) ((e b).1 r)
  have f1 : f ∈ Submodule.span w340002 S := Submodule.span_le.2 (fun b r => k b ((Submonoid.closure_le (S := (m.A V ⊤).toSubmonoid)).2
    (Set.range_subset_iff.2 (m.w643224 V)) r)) ((Algebra.adjoin_eq_span w340002 _).le ((m.full f).1 a))
  obtain ⟨r, hr⟩ := (LinearIndependent.repr li).exists_extend
  have r1 : ∀ x ∈ Submodule.span w340002 S, Finsupp.linearCombination w340002 (fun i : S => i.1) (r x) = x := fun x q =>
    (congrArg _ (LinearMap.congr_fun hr ⟨x, by simpa using q⟩)).trans (LinearIndependent.linearCombination_repr li _)
  have r2 : ∀ b ∈ m.A V ⊤, ∀ i, (r b i : ℂ) ∈ V := fun b q => Submodule.span_induction (p := fun b _ => ∀ i, (r b i : ℂ) ∈ V)
    (fun x q i => by
      classical
      rw [show r x = Finsupp.single ⟨x, q⟩ 1 from li ((r1 x (Submodule.subset_span q)).trans (by simp)), Finsupp.single_apply]
      split_ifs; exacts [V.one_mem, V.zero_mem]) (by simp) (fun _ _ _ _ a b i => by simpa using add_mem (a i) (b i)) (by
      rintro ⟨_, c, q, rfl⟩ x _ a i
      rw [Subring.smul_def, smul_eq_mul, ← Algebra.smul_def, map_smul]; exact mul_mem q.1 (a i)) ((e b).1 q)
  have w080042 : ∀ b ∈ m.v657442 V ⊤, ∀ (t : m.A V ⊤) i, V.valuation (r (b.1 * t.1) i : ℂ) < 1 := fun b q => by
    induction q using Submodule.span_induction with
    | mem b q =>
      obtain ⟨c, q, e⟩ := q
      intro t i
      rw [e, ← Algebra.smul_def, map_smul]
      exact (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le q ((V.valuation_le_one_iff _).2 (r2 _ t.2 i)))
    | zero => simp
    | add a b _ _ i j => exact fun t n => by simpa [add_mul] using Valuation.map_add_lt _ (i t n) (j t n)
    | smul a b _ i => exact fun t n => by simpa [mul_assoc, mul_left_comm] using i (a * t) n
  by_cases z : r f = 0
  · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 h.w844389.ne_top, by rw [← r1 f f1, z, map_zero, zero_smul]⟩
  obtain ⟨i, hi, w382937⟩ := (r f).support.exists_max_image (fun i => V.valuation (r f i : ℂ)) (Finsupp.support_nonempty_iff.2 z)
  have n := Finsupp.mem_support_iff.1 hi
  refine ⟨r f i, ⟨(r f i)⁻¹ • f, ?_⟩, fun q => ?_, (smul_inv_smul₀ n f).symm⟩
  · rw [← congrArg ((r f i)⁻¹ • ·) (r1 f f1), Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    refine sum_mem fun j q => ?_
    rw [smul_smul, Algebra.smul_def]
    refine mul_mem (m.w320738 ((V.valuation_le_one_iff _).1 ?_)) ((e _).2 (Submodule.subset_span j.2))
    simpa using inv_mul_le_one_of_le₀ (w382937 j q) zero_le
  · simpa [n] using w080042 _ q 1 i
theorem w290733 : ∃ w, m.v878938 V w := haveI := h.w844389; v485645 (f := T.ι.comp (m.A V ⊤).subtype) (w644635.comp Subtype.val_injective) (m.v657442 V ⊤)
theorem w331700 (u : m.v878938 V w) (a : f ∈ T.v062926 m.Γ) : ∃ c : w340002, w.valuation (T.ι f) = w.valuation (T.ι (algebraMap w340002 T.R c)) ∧
    ((c : ℂ) ∈ V → f ∈ m.A V ⊤) := by
  obtain ⟨c, b, n, rfl⟩ := h.v046139 a
  rw [Algebra.smul_def]
  exact ⟨c, by rw [map_mul, map_mul, u.v791575 n, mul_one], fun k => mul_mem (m.w320738 k) b.2⟩
theorem v509008 (u : m.v878938 V w) (a : f ∈ T.v062926 m.Γ) (i : T.ι f ∈ w) : f ∈ m.A V ⊤ :=
  let ⟨c, e, k⟩ := h.w331700 u a; k ((u.w220534 c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 i)))
theorem w733006 (k : ∀ w, m.v878938 V w → T.ι f ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨w, u⟩ := h.w290733
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  exact w568820 _ a (fun n => h.v509008 u (c n).1 ((c n).2 (w.toSubring.comap T.ι) fun g r =>
    (w584038 (T.ρ g).toRingEquiv f).subst (motive := (· ∈ w)) (k _ (u.v663963 r)))) b
theorem val (u : m.v878938 V w) (y : T.Ω) : ∃ c : w340002, w.valuation y = w.valuation (T.ι (algebraMap w340002 T.R c)) := by
  let κ := T.ι.comp (algebraMap w340002 T.R)
  suffices k : ∀ f, ∃ c, w.valuation (T.ι f) = w.valuation (κ c) by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    obtain ⟨c, e⟩ := k a
    obtain ⟨d, e'⟩ := k b
    exact ⟨c / d, by rw [map_div₀, e, e', ← map_div₀, ← map_div₀]; rfl⟩
  intro f
  by_cases z : f = 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  obtain ⟨i, j, l, n, e⟩ := w922021 w (fun i => T.ι (P.coeff i * f ^ i)) (by rw [← map_sum, ← eval_eq_sum_range, b, map_zero])
    ⟨_, Nat.lt_succ_self _, by simpa [a] using fun q => absurd q z⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨d, e1, -⟩ := h.w331700 u (c i).1
  obtain ⟨d', e2, -⟩ := h.w331700 u (c (i + (r + 1))).1
  obtain ⟨t, w694113⟩ := IsAlgClosed.exists_pow_nat_eq (d / d') r.succ_pos
  have n' := e ▸ (map_ne_zero w.valuation).2 n
  simp only [map_mul, map_pow, e1, e2, add_assoc, pow_add _ i, mul_left_comm _ (_ ^ i), mul_comm _ (_ ^ i)] at e n'
  refine ⟨t, (pow_left_inj₀ zero_le zero_le r.succ_ne_zero).1 ?_⟩
  rw [← map_pow _ (κ t), ← map_pow κ, w694113, map_div₀, map_div₀, 
    eq_div_iff (show w.valuation (κ d') ≠ 0 from left_ne_zero_of_mul (right_ne_zero_of_mul n')), mul_comm]
  exact (mul_left_cancel₀ (left_ne_zero_of_mul n') e).symm
theorem v807956 (le : A ≤ m.Γ) (u : m.v878938 V w) {a b : T.R} (ha : a ∈ T.v062926 A) (hb : b ∈ T.v062926 A) (w277002 : b ≠ 0)
    (t : T.ι a / T.ι b ∈ w) : ∃ s ∈ m.B V A, ∃ r ∈ m.B V A, w.valuation (T.ι s) = 1 ∧ s * a = r * b := by
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (C b * Polynomial.X - C a)
  have ne : ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    (Polynomial.map_ne_zero_iff (T.ρ (g i)).injective).2 fun z => w277002 (by simpa using congrArg (coeff · 1) z)
  have w747348 := (map_ne_zero_iff _ w644635).2 w277002
  have w022064 : (∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R)).eval₂ T.ι (T.ι a / T.ι b) = 0 := by
    rw [eval₂_finset_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e, mul_div_cancel₀ _ w747348])]
  generalize ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) = P at k ne w022064
  obtain ⟨j, hj, w382937⟩ := P.support.exists_max_image (fun n => w.valuation (T.ι (P.coeff n))) (support_nonempty.2 ne)
  obtain ⟨c, e1, -⟩ := h.w331700 u (k j)
  have c0 := e1 ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ w644635).2 (mem_support_iff.1 hj))
  have v : ∀ n, w.valuation (T.ι (c⁻¹ • P.coeff n)) = (w.valuation (T.ι (algebraMap w340002 T.R c)))⁻¹ * w.valuation (T.ι (P.coeff n)) :=
    fun n => by rw [Algebra.smul_def, map_mul, map_mul, ← RingHom.comp_apply, map_inv₀, map_inv₀]; rfl
  obtain ⟨s, s1, s2, w624511, w886459⟩ := v974137.T.v807956 w ((m.A V ⊤).map T.ι) (by rintro _ ⟨x, q, rfl⟩; exact (u ⟨x, q⟩).1) t (P.natDegree + 1)
    (fun n => T.ι (c⁻¹ • P.coeff n)) (fun n => ⟨_, h.v509008 u ((w409063 m.Γ).smul_mem (k n) _) ((w.valuation_le_one_iff _).1 (by
      by_cases q : n ∈ P.support
      · rw [v]; exact inv_mul_le_one_of_le₀ (e1 ▸ w382937 n q) zero_le
      · simp [notMem_support_iff.1 q])), rfl⟩) (by
      simp only [Algebra.smul_def, map_mul, mul_assoc, ← Finset.mul_sum]; rw [← eval₂_eq_sum_range, w022064, mul_zero])
    ⟨j, Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj), by rw [v, e1, inv_mul_cancel₀ c0]⟩
  have key : ∀ y ∈ Subring.closure (insert (T.ι a / T.ι b) ((m.A V ⊤).map T.ι : Set T.Ω)), IsIntegral ((m.A V ⊤).map T.ι) y →
      ∃ r ∈ m.B V A, T.ι r = y := fun y q i => by
    have i' : IsIntegral (m.A V ⊤) y := w566315 fun O o => w090660 i O (by rintro ⟨_, x, q, rfl⟩; exact o ⟨x, q⟩)
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := T.R) i'.tower_top
    refine ⟨r, m.w708764.2 ⟨fun g o => w644635 ((w584038 (T.ρ g).toRingEquiv r).symm.trans ((Subring.closure_le
      (t := (T.ext (T.ρ g).toRingEquiv).toRingHom.eqLocus (.id _))).2 ?_ q)), isIntegral_algebraMap_iff.1 i'⟩, rfl⟩
    rintro _ (rfl | ⟨x, q, rfl⟩)
    · exact (map_div₀ _ _ _).trans (congrArg₂ _ ((w584038 _ _).trans (congrArg _ (ha g o))) ((w584038 _ _).trans (congrArg _ (hb g o))))
    · exact (w584038 _ _).trans (congrArg _ (m.w887954 q g (le o)))
  obtain ⟨s, w407511, rfl⟩ := key s s1 w624511
  obtain ⟨r, r1, r2⟩ := key _ (mul_mem s1 (Subring.subset_closure (.inl rfl))) w886459
  exact ⟨s, w407511, r, r1, s2, w644635 (by rw [map_mul, map_mul, r2, mul_assoc, div_mul_cancel₀ _ w747348])⟩
theorem v308409 (a : f ∈ T.v062926 m.Γ) (i : IsIntegral (m.A V ⊤) f) : f ∈ m.A V ⊤ := let ⟨_, u⟩ := h.w290733; h.v509008 u a (u.int i)
theorem den (hp : p.Prime) (f : T.R) : ∃ n : ℕ, IsIntegral (m.A V ⊤) (p ^ n * f) := by
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  choose N k using fun n => show ∃ N : ℕ, (p : T.R) ^ N * P.coeff n ∈ m.A V ⊤ by
    obtain ⟨d, t, -, e⟩ := h.v046139 (c n).1
    obtain ⟨N, q⟩ := w870250 V hp h.w420516.1 (mem_algebraicClosure_iff.1 d.2)
    exact ⟨N, by simpa [e, Algebra.smul_def, mul_assoc] using mul_mem (m.w320738 (c := p ^ N * d) (by simpa using q)) t.2⟩
  refine ⟨∑ n ∈ Finset.range P.natDegree, N n, w568820 _ ((monic_scaleRoots_iff _).2 a) (fun n => ?_) (by
    rw [scaleRoots_eval_mul, b, mul_zero])⟩
  rw [coeff_scaleRoots]
  rcases lt_trichotomy n P.natDegree with l | rfl | l
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 l)).trans
      (Nat.le_mul_of_pos_right (∑ n ∈ Finset.range P.natDegree, N n) (Nat.sub_pos_of_lt l)))
    rw [← pow_mul, e, pow_add, ← mul_assoc, mul_comm (P.coeff n)]
    exact mul_mem (k n) (pow_mem (natCast_mem _ p) r)
  · simp [a]
  · simp [coeff_eq_zero_of_natDegree_lt l]
end w767388

end w581521.w397618.w534253.w558391
