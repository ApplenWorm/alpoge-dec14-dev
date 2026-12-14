module
public import P.M26443
public import P.M33268
public import P.M63384

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w314732

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem w364123 : w265536 fun o => (v080867 o : w314732 F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem w055326 (P D : (w314732 F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (v080867 o)).leadingCoeff⁻¹ * P.map (v080867 o))).coeff i) ∈
      w314732 F H := by
  refine w819992 (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun w085426 => ⟨fun o => (P.coeff w085426.1).1 o * ((D.coeff w085426.2).1 o)⁻¹,
      (w314732 F H).mul_mem (P.coeff w085426.1).2 (v400669 (D.coeff w085426.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (v080867 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem w282516 (P : (w314732 F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (v080867 o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem w197195 {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    w829881 N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine w597581 ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem w137020 (D P : (w314732 F H)[X]) (hD : ∀ o, D.map (v080867 o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (v080867 o) = P.map (v080867 o)) :
    ∃ q : (w314732 F H)[X], ∀ o, q.map (v080867 o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (v080867 o)).natDegree
  have w317558 : ∀ o, w829881 D.natDegree (X ^ s o * (C (D.map (v080867 o)).leadingCoeff⁻¹ * D.map (v080867 o))) :=
    fun o => w197195 (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := w176930
    (fun o => X ^ s o * (C (D.map (v080867 o)).leadingCoeff⁻¹ * D.map (v080867 o))) _ (fun o => (w317558 o).2)
    (w055326 D D s)
  obtain ⟨P', -, hP'⟩ := w176930
    (fun o => X ^ s o * (C (D.map (v080867 o)).leadingCoeff⁻¹ * P.map (v080867 o))) (D.natDegree + P.natDegree)
    (fun o => (w282516 P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (w055326 P D s)
  have w295639 : w829881 D.natDegree D' := w364123.w961559 fun o => by
    rw [hD']
    exact w317558 o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ w295639.v730958, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (w317558 o).v730958]

theorem w928793 (D : (w314732 F H)[X]) (hD : ∀ o, D.map (v080867 o) ≠ 0) :
    ∃ l : (w314732 F H)[X], w974128 D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (v080867 o)).natDegree
  obtain ⟨l, -, hl⟩ := w176930
    (fun o => X ^ s o * (C (D.map (v080867 o)).leadingCoeff⁻¹ * (1 : (w314732 F H)[X]).map (v080867 o)))
    (D.natDegree + (1 : (w314732 F H)[X]).natDegree)
    (fun o => (w282516 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (w055326 1 D s)
  refine ⟨l, w364123.w730560 fun o => ?_⟩
  unfold w974128
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (w197195 (hD o) natDegree_map_le).1

private theorem w339915 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (w314732 F H)[X][Y]} (hG : w829881 n G)
    (hxy : ∀ o, w309741 (x o) (y o) (G.map (mapRingHom (v080867 o)))) (D : (w314732 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (v080867 o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (v080867 o) ≠ 0 := by
  have := (hxy o).v245173
  have hnorm := (hxy o).w842894 (D.map (mapRingHom (v080867 o))) natDegree_map_le
  rw [(hG.map _).v416253, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem w185212 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (w314732 F H)[X][Y]} (hG : w829881 n G)
    (hxy : ∀ o, w309741 (x o) (y o) (G.map (mapRingHom (v080867 o)))) (D E : (w314732 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (v080867 o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (w795580 : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (v080867 o)) - E.map (mapRingHom (v080867 o))) = 0) :
    ∃ q : (w314732 F H)[X][Y], ∀ o, q.map (mapRingHom (v080867 o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := w339915 hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (v080867 o)) =
      ((E * q) %ₘ G).map (mapRingHom (v080867 o)) := by
    intro o
    have w039175 : (G.map (mapRingHom (v080867 o))).Monic := (hG.map _).v730958
    rw [map_modByMonic _ hG.v730958]
    refine sub_eq_zero.1 ((hxy o).w135402 ?_ ?_)
    · rw [(hG.map _).v416253]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact w795580 o
      · exact (degree_modByMonic_lt _ w039175).trans_eq
          (by rw [degree_eq_natDegree w039175.ne_zero, (hG.map _).v416253])
    · have w736210 := (hxy o).aeval_eq_zero
      have w307765 := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (v080867 o)))) hpq
      have w245098 := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (v080867 o))) (G.map (mapRingHom (v080867 o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, w736210, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB w245098 w307765 ⊢
      rw [w245098]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (v080867 o)))) * w307765 -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have w639332 : ∀ j, ∃ w868977 : (w314732 F H)[X], ∀ o, w868977.map (v080867 o) = (Q o).coeff j := fun j =>
    w137020 _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose w868977 w226671 using w639332
  refine ⟨∑ j ∈ Finset.range n, monomial j (w868977 j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, w226671,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((w795580 o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem w407769 {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, w903800, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have w618577 : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, w618577]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ w903800), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem w423431 {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : w829881 m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : w829881 m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).v416253
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine w407769 _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem w508572 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (w314732 F H)[X][Y]} (hG : w829881 n G)
    (hxy : ∀ o, w309741 (x o) (y o) (G.map (mapRingHom (v080867 o)))) {π : (w314732 F H)[X]}
    (hπ : w829881 m π) {b ρ ρ' : w314732 F H} (hρ : ρ * ρ' = 1) (E : (w314732 F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (v080867 o))) ≠ 0) :
    ∃ (U : (w314732 F H)[X][Y]) (D : (w314732 F H)[X]), (∀ o, D.map (v080867 o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := w339915 hG hxy E hE
  set r := resultant G E n E.natDegree
  set w961724 : (w314732 F H)[X][X] := π.map C - C (C ρ * X + C b)
  have w651083 : w961724.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant w961724 (r.map C) w651083 natDegree_map_le (Or.inl hm.ne')
  set w : (w314732 F H)[X] := C ρ' * (π - C b)
  set φ : (w314732 F H)[X][X] →+* (w314732 F H)[X] := eval₂RingHom (compRingHom w) X
  have w744408 : ∀ s : (w314732 F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have w018247 : ∀ s : (w314732 F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have w650744 : φ w961724 = 0 := by
    have w694965 : C ρ * C ρ' = (1 : (w314732 F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [w961724, map_sub, w744408, w018247, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * w694965
  have hcomp : (resultant w961724 (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, w650744, zero_mul, zero_add, w744408, w018247] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant w961724 (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : v080867 o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant w961724 (r.map C) m r.natDegree).map (v080867 o) =
        resultant ((π.map (v080867 o)).map C - C (C (v080867 o ρ) * X + C (v080867 o b)))
          ((r.map (v080867 o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [w961724, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact w423431 hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end w314732

end w439130.w250134
