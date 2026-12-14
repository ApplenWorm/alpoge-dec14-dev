import P.M00775
import P.M58801
import P.M08473
import P.M14500
import P.M44118

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

namespace w457950

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def w027527 : v129527 K dep →ₐ[K] MvPolynomial (v973332 dep) (v129527 K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem w617504 (F : v129527 K dep) : (w027527 F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [w027527]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [w027527]

theorem w771522 {G : v129527 K dep} (hG : G ∈ supported K {v : v973332 dep | v.1.2 = 0}) :
    w073250 p dep K G = w027527 G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : v973332 dep | v.1.2 = 0} → v973332 dep)).range by rwa [← supported_eq_range_rename])
  suffices e : (w073250 p dep K).comp (rename Subtype.val) = w027527.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, w573381⟩ := v
  have hv' : v.1.2 = 0 := w573381
  have hu := w711854.w995281 (p := p) (K := K) v
  have hu' := w711854.w995281 (p := p) (K := v129527 K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w711854.w252844, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', w027527, aeval_X]

omit [Fact p.Prime] in
theorem w589581 (β : v174850 dep) :
    (∀ j, (w027527 (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧ (w027527 (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : v174850 dep) (a : v973332 dep),
      ((∀ j, (w027527 (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧ (w027527 (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (w027527 (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (w027527 (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (w027527 (monomial (γ + single a 1) (1 : K))).coeff j =
        (w027527 (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (w027527 (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, w027527, aeval_X, ← w027527, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (w027527 (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem w680044 {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β = P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk w713276
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) w713276
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, w573381⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero w573381) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem w236123 [CharP K p] (i : ℕ) (b : v174850 dep) (c : K) {k : v174850 dep}
    (hk : k ∈ (w027527 (monomial (w846084.up id (fun _ => p ^ i) b) c)).support) (v : v973332 dep) :
    p ^ i ∣ k v := by
  let φK : v129527 K dep →ₐ[K] v129527 K dep := aeval fun v => X v ^ p ^ i
  let w587322 : MvPolynomial (v973332 dep) (v129527 K dep) →ₐ[v129527 K dep] MvPolynomial (v973332 dep) (v129527 K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : v129527 K dep →ₐ[K] MvPolynomial (v973332 dep) (v129527 K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (w846084.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (w846084.w120083 (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : w027527.comp φK = (w587322.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, w587322, χ, aeval_X, map_pow, w027527, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := w846084.w182281 (f := id) (e := fun _ => p ^ i) (φ := w587322)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, w846084.w299049 Function.injective_id]
  exact dvd_mul_right _ _

def w712809 (q : ℕ) (a : v174850 dep) : v174850 dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem w831104 (q : ℕ) (a : v174850 dep) : w712809 q a ≤ a := fun v => by
  simp only [w712809, mapRange_apply]
  exact Nat.mod_le _ _

theorem w417177 [Finite ι] [CharP K p] {m : ℕ} {β : v174850 dep} (hβ : ∀ v, β v < p ^ m)
    (a : v174850 dep) (c : K) :
    (w027527 (monomial a c)).coeff β =
      (w027527 (monomial (w712809 (p ^ m) a) (1 : K))).coeff β * monomial (a - w712809 (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := w846084.w538312 (f := id) (e := fun _ => p ^ m) (b := a - w712809 (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, w712809, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (w712809 (p ^ m) a) (1 : K) * monomial (a - w712809 (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (w831104 _ a), one_mul]
  rw [hm, map_mul, ← hb, w680044 hβ _ _ fun k hk v => w236123 m b c hk v,
    w617504]

end w457950

open w457950 in
theorem w510258 : w560482 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have w190203 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have w800715 : ∀ a ∈ G.support, ∀ w : v973332 (w158898 r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, w236181, w539980⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (w712809 (p ^ m)))
  obtain ⟨a₀, ha₀, w318080⟩ := Finset.mem_image.1 w236181
  have w885866 : ∀ v, β v < p ^ m := fun v => by
    rw [← w318080]
    simp only [w712809, mapRange_apply]
    exact Nat.mod_lt _ w190203
  have w054397 : ∀ {a}, w712809 (p ^ m) a = β → β ≤ a := fun h => h ▸ w831104 _ _
  set H := ∑ a ∈ G.support.filter (fun a => w712809 (p ^ m) a = β), monomial (a - β) (G.coeff a) with w736681
  have hD : D p K β G = H := by
    rw [w258541, w771522 hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, w736681, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [w417177 w885866]
    split_ifs with h
    · rw [h, (w589581 β).2, one_mul]
    · rw [by_contra fun h' => h ((w539980 (Finset.mem_image_of_mem _ ha) ((w589581 _).1 β h')).antisymm
        ((w589581 _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, w712809 (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have w152520 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [w736681, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha w713276
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => w713276 ?_)
        rw [← tsub_add_cancel_of_le (w054397 (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (w054397 w318080)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, w318080⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ w158898 r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have w640775 : ∀ l, w199037 p (w158898 r (m + 1)) K (X l) =
      X (w846084.v906890 h0 l) ^ (fun l => p ^ (w158898 r (m + 1) l - 1)) l := fun l => by
    rw [w199037, aeval_X, ← w846084.w995281 (p := p) (w846084.v906890 h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := w846084.w767608 w640775 (R := H) fun b hb => by
    obtain ⟨a, ha, w960052, rfl⟩ := hHs b hb
    refine w846084.w538312 (fun l l' hl => congrArg (fun w : v973332 (w158898 r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, w800715 a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← w960052]
      simp only [w158898, Nat.add_sub_cancel, w712809, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have w795580 : ∀ b ∈ H.support, v957260 p 1 b = γ - v957260 p 1 β := fun b hb => by
    obtain ⟨a, ha, w960052, rfl⟩ := hHs b hb
    have e : v957260 p 1 a = v957260 p 1 (a - β) + v957260 p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (w054397 w960052)]
      exact map_add _ _ _
    have := w423200.1 hγ a ha
    linarith
  have w712655 : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - v957260 p 1 β := fun a ha => by
    rw [← w846084.w465123 (p := p) h0]
    exact w795580 _ (hsupp a ha)
  have w713276 : h ≠ 0 := by
    rintro rfl
    exact w152520 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 w713276
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, w713276, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have w451967 : ∀ v ∈ β.support, v.1.2 = 0 := fun v w573381 => by_contra fun h =>
      Finsupp.mem_support_iff.1 w573381 (Nat.eq_zero_of_le_zero ((w054397 w318080 v).trans (w800715 a₀ ha₀ v h).le))
    have w220495 : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * w269440 p v) ≤ 1 := fun v w573381 => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (w885866 v).le
      simp only [Pi.one_apply, one_mul, w269440, w451967 v w573381, zero_add, pow_one, w158898]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v w573381 v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [w451967 v (Finset.mem_coe.1 w573381), w451967 v' (Finset.mem_coe.1 hv')]
    calc v957260 p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * w269440 p v) := by
          rw [v957260, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum w220495
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (w712655 b (MvPolynomial.mem_support_iff.2 hb)).trans (w712655 a₁ ha₁).symm
  · rw [w712655 a₁ ha₁]
    linarith [w846084.w166256 (p := p) β]

end w439130.w846084
