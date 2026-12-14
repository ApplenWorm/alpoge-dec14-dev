module
public import P.M89084

@[expose] public section

namespace w439130.v648205.w308999
namespace w147819
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem w365804 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : w260135) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem w245586 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : w260135) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem v199254 (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem w991419 (F : w260135) (n : ℕ) : (v608009 F).coeff n = derivative (F.coeff n) := by
  rw [v608009, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem w554586 (F G : w260135) : v608009 (F + G) = v608009 F + v608009 G := by
  ext1 n; simp [w991419]

theorem w208710 (n : ℕ) (c : ℚ[X]) : v608009 (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [w991419, coeff_monomial]; split_ifs <;> simp

theorem w643611 (D : Derivation ℚ M M) (u v : M) (F : w260135) :
    D (aevalAeval u v F) = aevalAeval u v (v608009 F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, w554586, hp, hq]; ring
  | monomial n c =>
    rw [w208710, w365804, w365804, w365804]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem w468202 {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem w986015 {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem w993107 (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def v591821 (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem w729564 (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (w573381 : v ∈ O) (F : w260135) :
    aevalAeval u v F ∈ O := by
  have h := w245586 (v591821 O hQ).val (⟨u, hu⟩ : v591821 O hQ) ⟨v, w573381⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : v591821 O hQ) ⟨v, w573381⟩ F).2

theorem w146846 (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : w260135) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : v591821 O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : v591821 O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : v591821 O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : v591821 O hQ) ⟨b, hb⟩ F, w365804,
      w365804]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : v591821 O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(v591821 O hQ).val) hk
  simp only [map_sub, map_mul, w245586, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact w986015 O k.2 hab

theorem w555494 [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra w713276
  push Not at w713276
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using w713276 _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : w209440 M) (O : ValuationSubring M)

theorem w683184 : P.v939668 O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem w776001 {φ ψ : M} (h₁ : P.v939668 O φ) (h₂ : P.v939668 O ψ) :
    P.v939668 O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem w380227 {c u v : M} (hc : O.valuation c < 1) :
    P.v939668 O (c * (P.v511422 u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem w904897 {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.v939668 O (f i)) :
    P.v939668 O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w683184 P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w776001 P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem w955205 [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have w146819 : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have w751302 : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) w751302
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), w146819] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, w146819]
  simp only [id]
  ring

theorem v930985 (hS : v114827) : w768047 := by
  classical
  intro M _ _ _ P O G A hG w387345 hadj hQ w559697
  obtain ⟨w214244, w262715, w541848, w797225⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have w000881 : ∀ (u : M) (F : w260135),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => w365804 _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := v199254 P.D₁ ⟨w, hw, h0⟩
    rw [w214244] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG w387345
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have w779249 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [w000881, hg, derivative_map]
  have w432456 : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (v608009 G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have w736210 : aevalAeval P.x ρ G = 0 := (w000881 ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := w643611 P.D₁ P.x ρ G
    have h2 := w643611 P.D₂ P.x ρ G
    rw [w736210, map_zero, w214244, mul_one, w779249] at h1
    rw [w736210, map_zero, w541848, mul_zero, zero_add, w779249] at h2
    exact ⟨w736210, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (w432456 _ h).2.2.1
    rw [w797225] at h2
    exact one_ne_zero h2
  have w795580 : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.v939668 O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [w000881, w000881, ← ha, ← hg, w955205 hgm hsep w795580 hy]
  refine w904897 P O _ _ fun ρ hρ => ?_
  have w401770 : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨w736210, hd, w998458, himp⟩ := w432456 ρ w401770
  have w751302 : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, w998458] at w797225
    exact zero_ne_one w797225
  have w832663 : aevalAeval P.x ρ A = a.eval ρ := by rw [w000881, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx w736210
    rw [w832663, w779249] at hc
    have hj : P.v511422 P.x (P.y - ρ) = 1 := by simp [w209440.v511422, w214244, w541848, w797225, w998458]
    convert w380227 P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have w724196 : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using w729564 O hQ hx hx (C c)
  obtain ⟨n, hn, w865778⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [v810589] using w559697
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (w724196 n)) w865778
  obtain ⟨α, hα, w052096⟩ := w555494 O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        w993107 O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have w902626 : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp w052096.le
    simpa using O.sub_mem hx h
  have w873977 : ρ ∈ O :=
    w468202 hgm (fun k => by simpa [hg, coeff_map] using w724196 (G.coeff k)) w401770
  obtain ⟨β, hβ, w789475⟩ := w555494 O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← w365804, ← sub_zero (aevalAeval α ρ G), ← w736210]
      exact w146846 O hQ w902626 hx w873977 (by rw [← Valuation.map_neg, neg_sub]; exact w052096) G)
  obtain ⟨p', q', r', w480449⟩ := w387345
  have hk := congrArg (aevalAeval P.x ρ) w480449
  simp only [map_add, map_mul, map_one, w736210, mul_zero, add_zero, w779249] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.v511422 (P.x - α) (P.y - ρ) = 1 := by
    simp [w209440.v511422, w214244, w541848, w797225, w998458, v199254 P.D₁ hα, v199254 P.D₂ hα]
  have e2 : P.v511422 (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [w209440.v511422, w262715, w797225, w998458, v199254 P.D₁ hβ, v199254 P.D₂ hβ]
  have w438376 : P.x - α ≠ 0 := fun h => by
    have h1 := v199254 P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [w214244] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.v511422 (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.v511422 (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases w824229 : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp w824229]; exact v199254 P.D₁ hβ
      rw [w824229, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have w278159 : a.eval ρ ∈ O := w832663 ▸ w729564 O hQ hx w873977 A
  refine w776001 P O (w380227 P O ?_) (w380227 P O ?_)
  · exact w986015 O (mul_mem w278159 (w729564 O hQ hx w873977 q')) w052096
  · rw [Valuation.map_neg]
    exact w986015 O (mul_mem w278159 (w729564 O hQ hx w873977 p')) w789475

end w147819

theorem w402701 : w147819 := w147819.v930985

end w439130.v648205.w308999
