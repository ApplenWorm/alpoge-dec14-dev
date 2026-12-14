module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w678403 (σ : w935068 g M ≃ w935068 g M)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) :
    w636089 m ≃ w636089 (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem w652573 (σ : w935068 g M ≃ w935068 g M)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (s : w636089 m) :
    w617845 (w678403 σ m s) = σ (w617845 s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem w674680 (σ : w935068 g M ≃ w935068 g M)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (s : w636089 m) :
    (w678403 σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem w859913 (σ : w935068 g M ≃ w935068 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ)
    (n : w636089 m → Fin g → ℤ) (s : w636089 m) :
    w870620 (n ∘ (w678403 σ m).symm) (w678403 σ m s) = w870620 n s := by
  funext j
  simp [w870620, w652573, hσ]

private theorem w247372 (σ : w935068 g M ≃ w935068 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ)
    (n : w636089 m → Fin g → ℤ) :
    w616436 (n ∘ (w678403 σ m).symm) = w616436 n := by
  unfold w616436
  exact (Fintype.sum_equiv (w678403 σ m) _ _ fun s => by
    rw [w859913 σ hσ]).symm

private theorem w237526 (σ : w935068 g M ≃ w935068 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ)
    (n : w636089 m → Fin g → ℤ) :
    w940007 (n ∘ (w678403 σ m).symm) = w940007 n := by
  unfold w940007
  exact (Fintype.sum_equiv (w678403 σ m) _ _ fun s => by
    rw [w859913 σ hσ, w674680]).symm

private theorem w725310 (hM : 0 < M)
    {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ} (n : w636089 m → Fin g → ℤ) :
    w397868 n = w281611 M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((w617845 s).1 j : ℕ) : ℤ)) * (((w617845 s).2 j : ℕ) : ℤ)) := by
  have w646646 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [w397868, w281611, ← Complex.exp_int_mul]
  congr 1
  simp only [w870620, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem w147579 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (w281611 M 1) = w281611 M k) (t : ℤ) :
    φ (w281611 M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, w281611, Complex.exp_int_mul]

private theorem w127194 (M k a b r d : ℕ) (t : ℤ) (w646646 : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem w632023 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (w281611 M 1) = w281611 M k)
    {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ} (n : w636089 m → Fin g → ℤ) :
    φ (w397868 n) = (∏ s : w636089 m, w566588 M k (w617845 s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, w870620 n s j *
        ((k * ((w617845 s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have w646646 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [w725310 hM, w147579 φ k hφ]
  simp only [w566588, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((w617845 s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [w870620, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact w127194 M k _ _ _ _ _ w646646 (Nat.mod_add_div _ _)

private theorem w818313 (k : ℕ)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (w566588 M k) (w566588 M k) x ^ m x =
      ∏ s : w636089 m, w566588 M k (w617845 s) := by
  rw [Fintype.prod_sigma]
  simp only [w617845, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem w958872 (g M : ℕ) (hM : 0 < M) : w350998 g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := w678403 σ m
  let E : (w636089 m → Fin g → ℤ) ≃
      (w636089 (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have w045833 : Finite {n : w636089 m → Fin g → ℤ //
      w616436 n = A ∧ w940007 n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : w636089 m → Fin g → ℤ //
      w616436 n = A ∧ w940007 n = v}
  have hcoeff : w992656 (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : w636089 m → Fin g → ℤ // w616436 n = A ∧ w940007 n = v},
        w397868 (E n.1) := by
    have key : ∀ n, (w616436 n = A ∧ w940007 n = v) ↔
        (w616436 (E n) = A ∧ w940007 (E n) = v) := fun n => by
      rw [hE, w247372 σ hσ1, w237526 σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : w636089
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // w616436 n' = A ∧
        w940007 n' = v} => w397868 n'.1).symm
  rw [hcoeff, w992656, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    w818313]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [w632023 hM φ k hφ, hE, w397868]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, w859913 σ hσ1, w652573, hσ, w935257]

end w439130.w611278
