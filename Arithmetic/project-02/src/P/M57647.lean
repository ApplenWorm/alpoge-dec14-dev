module
public import P.M86919
public import P.M31654
import all P.M31654

@[expose] public section

noncomputable section

open NumberField Polynomial
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w348782 {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : w829881 n E)
    (hxy : w309741 x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.v245173
  have hnorm := hxy.w842894 (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).v416253, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem v100803.w508572 {R : Type} [CommRing R] (ν : v100803 R) {G : ℕ → ℕ} (hG : w767388 G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : w829881 n E) {π : R[X]} (hπ : w829881 m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (w745764 : ν.w284285.size E ≤ G^[i] b)
    (hQ : ν.w284285.size Q ≤ G^[i] b) (hπ' : ν.v185148.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (w784983 : ν.size ρ ≤ G^[i] b) (w885717 : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.w284285.size U ≤ G^[i + 50] b ∧ ν.v185148.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        w309741 x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have w308868 : Q.natDegree ≤ G^[i] b := ν.v185148.v951357 hG hQ
  obtain ⟨u, v, -, -, huv, -, w573381⟩ :=
    ν.v185148.w677506 hG w745764 hQ hn' w308868 hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.v185148.size r ≤ G^[i + 5] b := ν.v185148.w014122 hG w745764 hQ hn' w308868
  set w961724 : R[X][X] := π.map C - C (C ρ * X + C c)
  have w864123 : w961724.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have w745081 : ν.v185148.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.v185148.v707039 hG (ν.v185148.v904578 hG (hG.up (ν.w655083 hG w784983) (by omega)) (ν.w610292 hG))
      (hG.up (ν.w655083 hG hc) (by omega))
  have w636156 : ν.w284285.size w961724 ≤ G^[i + 5] b :=
    hG.up (ν.w284285.v796781 hG (hG.up (ν.w213079 hG hπ') (by omega)) (ν.v185148.w655083 hG w745081)) (by omega)
  have w045884 : ν.w284285.size (r.map C) ≤ G^[i + 5] b := ν.w213079 hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.v951357 hG hr
  have w390114 : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.v185148.w677506 hG w636156 w045884 w390114 hrd w864123 natDegree_map_le (Or.inl hm.ne')
  have hD : ν.v185148.size (resultant w961724 (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.v185148.w014122 hG w636156 w045884 w390114 hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.v185148.size w ≤ G^[i + 2] b :=
    ν.v185148.v904578 hG (hG.up (ν.w655083 hG w885717) (by omega)) (ν.v185148.v796781 hG hπ' (ν.w655083 hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have w022619 : ν.v185148.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have w795580 : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.v185148.v951357 hG hb') (by omega))
    have w639332 : ∀ j, ν.v185148.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.w702655 hG (ν.v185148.w940624 hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.v185148.w214703 hG (ν.v185148.w810820 hG w795580 w639332) (ν.w610292 hG)
  have w225531 : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have w774950 : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have w489351 : ψ w961724 = 0 := by
    have w694965 : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [w961724, map_sub, w225531, w774950, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * w694965
  have hcomp : (resultant w961724 (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, w489351, zero_mul, zero_add, w225531, w774950] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant w961724 (r.map C) m r.natDegree,
    hG.up (ν.w284285.v904578 hG (i := i + 24) (ν.v185148.w655083 hG w022619) (hG.up w573381 (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy w307765
    have hr0 : r.map φ ≠ 0 := w348782 φ hE hxy Q w307765
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant w961724 (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [w961724, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact w314732.w423431 hm (hπ.map _) hr0 natDegree_map_le hc0

theorem w314732.w125758 {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (w314732 F H)[X]) (hD : ∀ o, D.map (w314732.v080867 o) ≠ 0) :
    ∃ l : (w314732 F H)[X], w974128 D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (v080867 o)).natDegree
  obtain ⟨l, hl', hl⟩ := w176930
    (fun o => X ^ s o * (C (D.map (v080867 o)).leadingCoeff⁻¹ * (1 : (w314732 F H)[X]).map (v080867 o)))
    (D.natDegree + (1 : (w314732 F H)[X]).natDegree)
    (fun o => (w282516 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (w055326 1 D s)
  refine ⟨l, w364123.w730560 fun o => ?_, by simpa using hl'⟩
  unfold w974128
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (w197195 (hD o) natDegree_map_le).1

end w439130.w250134
