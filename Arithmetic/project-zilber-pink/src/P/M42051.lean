module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w433461 {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem w576126 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (w433461 S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem w010368 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (w433461 S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem w917409 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (w433461 S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem w792896 {X : Type*} (Q : MvPolynomial X ℂ) :
    w433461 Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem w633426
    {Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, w862460 m = d ∧ w698547 m = e) (d' e' : ℕ) :
    w508611 d' e' Q = Q ∨ w508611 d' e' Q = 0 := by
  unfold w508611
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem w029925
    (hcomp : w866161 g M) (w354342 : w840056 g M) (hM : 0 < M)
    {Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, w862460 m = d ∧ w698547 m = e)
    (hF : ∀ A v, w855833 Q A v = 0) : Q ∈ w211493 g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have w573381 : eval (w644496 M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := w354342 hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases w633426 hQ d' e' with h | h
  · rw [h]; exact w573381
  · rw [h]; exact map_zero _

private theorem w195722
    (hfin : w933141 g M) (w354342 : w840056 g M)
    (huniq : w574196 g) (w119982 : w804849 g M) (hM : 0 < M)
    {Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), w137641 τ →
      eval (w644496 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : w855833 Q A v = 0 := by
  have h := huniq (M ^ 2) (fun w294945 => w855833 Q w294945.1 w294945.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro w294945 w713276
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
    exact (w119982 hfin hM m w294945.1 w294945.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := w354342 hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem w452123
    (hcomp : w866161 g M) (hfin : w933141 g M)
    (w354342 : w840056 g M) (w119982 : w804849 g M)
    (w441061 : w175462) (hM : 0 < M)
    {Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, w862460 m = d ∧ w698547 m = e)
    (hF : ∀ A v, w855833 Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ |
      P ∈ w211493 g M ∧ ∀ m, P.coeff m ∈ w101956 M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun w294945 m =>
      w992656 (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) w294945.1 w294945.2
  have ha : ∀ j s, a j s ∈ w101956 M := fun j s => (w119982 hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ w294945, w855833 (w433461 S q) w294945.1 w294945.2 =
      ∑ s, q s * a w294945 s := by
    intro q w294945
    unfold w855833
    rw [Finset.sum_subset (w917409 S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [w576126]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, w792896]
    exact hF j.1 j.2
  have w477261 := w441061 (w101956 M) S _ a ha _ hp
  have w428092 := Submodule.mem_map_of_mem (f := w433461 S) w477261
  rw [Submodule.map_span, w792896] at w428092
  refine Submodule.span_mono ?_ w428092
  rintro _ ⟨q, ⟨w469301, w190203⟩, rfl⟩
  refine ⟨w029925 hcomp w354342 hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (w917409 S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact w190203 (A, v)
  · exact w010368 S q w469301

theorem w608358 : w917423 := by
  intro g M hcomp hfin w354342 huniq w119982 w441061 hM P hP
  classical
  set B := P.support.image fun m => (w862460 m, w698547 m)
  have hsum : ∑ de ∈ B, w508611 de.1 de.2 P = P := by
    unfold w508611
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => w862460 m = de.1 ∧ w698547 m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (w862460 m, w698547 m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine w452123 hcomp hfin w354342 w119982 w441061 hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact w195722 hfin w354342 huniq w119982 hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end w439130.w611278
