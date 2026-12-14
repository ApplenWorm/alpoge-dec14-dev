module
public import P.M89264
public import P.M30460

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w800507 (σ : w935068 g M ≃ w935068 g M) :
    w043739 g M ≃ w043739 g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma w169603 (σ : w935068 g M ≃ w935068 g M)
    (x : w043739 g M) :
    w646209 (w800507 σ x) = σ (w646209 x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma w008854 (σ : w935068 g M ≃ w935068 g M)
    (x : w043739 g M) : w986586 (w800507 σ x) = w986586 x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma w085580 (σ : w935068 g M ≃ w935068 g M) (f : Fin g → ℚ)
    (x : w043739 g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : w935068 g M × Fin g => f p.2)
        (w800507 σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : w935068 g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma w591332 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) (z : Fin g → ℂ)
    (x : w043739 g M) :
    w709934 M τ σ ε z x =
      ε (w646209 x) * w170417 M τ z (w800507 σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def w067891 (ε : w935068 g M → ℂ) (m : w043739 g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (w646209 x) ^ m x

private lemma w446605 (ε : w935068 g M → ℂ)
    (m : w043739 g M →₀ ℕ) :
    w067891 ε m = ∏ s : w054800 m, ε (w646209 s.1) := by
  rw [w067891, Fintype.prod_sigma]
  simp

private def w138445 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (P : MvPolynomial (w043739 g M) ℂ) :
    MvPolynomial (w043739 g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (w800507 σ) m) (P.coeff m * w067891 ε m)

private lemma w779848 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (P : MvPolynomial (w043739 g M) ℂ) :
    eval (w170417 M τ z) (w138445 σ ε P) =
      eval (w709934 M τ σ ε z) P := by
  rw [eval_eq' (w709934 M τ σ ε z), w138445, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [w591332, mul_pow, Finset.prod_mul_distrib, w067891,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (w800507 σ).symm _ _ fun y => by simp

private lemma w228734 (P : MvPolynomial (w043739 g M) ℂ)
    (S : Finset (w043739 g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    w800728 P A v = ∑ m ∈ S, P.coeff m * w724644 m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma w544887 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (P : MvPolynomial (w043739 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    w800728 (w138445 σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * w067891 ε m *
        w724644 (Finsupp.equivMapDomain (w800507 σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (w800507 σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (w800507 σ x)
  have hcoeff : ∀ m ∈ P.support,
      (w138445 σ ε P).coeff (Finsupp.equivMapDomain (w800507 σ) m) =
        P.coeff m * w067891 ε m := by
    intro m hm
    rw [w138445, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (w138445 σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (w800507 σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [w138445, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [w228734 _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma w829021 (hM : 0 < M) (m : w043739 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : w054800 m → Fin g → ℤ | w694571 n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : w445027 n s j * w445027 n s j ≤ A j j := by
    rw [← hn, w694571, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => w445027 n s j * w445027 n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : w445027 n s j =
      (n s j : ℚ) + (((w646209 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((w646209 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have w350689 : (((w646209 s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((w646209 s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (w445027 n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (w445027 n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def w027897 (σ : w935068 g M ≃ w935068 g M)
    (m : w043739 g M →₀ ℕ) :
    w054800 (Finsupp.equivMapDomain (w800507 σ) m) ≃ w054800 m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (w800507 σ).symm

private lemma w114533 {X : Type*} [AddCommMonoid X]
    (σ : w935068 g M ≃ w935068 g M) (m : w043739 g M →₀ ℕ)
    (n : w054800 m → Fin g → ℤ) (f : w043739 g M → (Fin g → ℤ) → X) :
    ∑ s : w054800 (Finsupp.equivMapDomain (w800507 σ) m), f s.1 (n (w027897 σ m s)) =
      ∑ s : w054800 m, f (w800507 σ s.1) (n s) :=
  Fintype.sum_equiv (w027897 σ m) _ _ fun s => by
    show f s.1 _ = f (w800507 σ ((w800507 σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma w584700 (σ : w935068 g M ≃ w935068 g M)
    (m : w043739 g M →₀ ℕ) (s : w054800 (Finsupp.equivMapDomain (w800507 σ) m)) :
    s.1 = w800507 σ (w027897 σ m s).1 :=
  ((w800507 σ).apply_symm_apply s.1).symm

private lemma w804311 (σ : w935068 g M ≃ w935068 g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : w043739 g M →₀ ℕ) (n : w054800 m → Fin g → ℤ)
    (s : w054800 (Finsupp.equivMapDomain (w800507 σ) m)) :
    w445027 (fun s => n (w027897 σ m s)) s = w445027 n (w027897 σ m s) := by
  funext j
  simp only [w445027]
  rw [w584700 σ m s, w169603, hσ1]

private lemma w652808 (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      w281611 M k ^ x := by
  rw [w281611, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma w207046 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (w281611 M 1) = w281611 M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have w646646 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, w652808, map_zpow₀, hφ, ← w652808,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma w391931 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (w281611 M 1) = w281611 M k)
    (σ : w935068 g M ≃ w935068 g M) (hσ : ∀ c, σ c = w935257 hM k c)
    (m : w043739 g M →₀ ℕ) (n : w054800 m → Fin g → ℤ) :
    w067891 (w566588 M k) m * w905437 (fun s => n (w027897 σ m s)) =
      φ (w905437 n) := by
  have w063764 := w114533 σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((w646209 x).1 j : ℕ) : ℚ) / M) *
      (((w646209 x).2 j : ℕ) : ℚ) / M
  simp only [w905437, w445027]
  rw [w063764, w446605]
  simp only [w169603, hσ, w935257, w566588, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact w207046 φ k hφ hM (n s j) _ _

private lemma w826564 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (w281611 M 1) = w281611 M k)
    (σ : w935068 g M ≃ w935068 g M) (hσ : ∀ c, σ c = w935257 hM k c)
    (m : w043739 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    w067891 (w566588 M k) m *
        w724644 (Finsupp.equivMapDomain (w800507 σ) m) A v =
      φ (w724644 m A v) := by
  have hσ1 : ∀ x : w043739 g M,
      (w646209 (w800507 σ x)).1 = (w646209 x).1 := by
    intro x
    rw [w169603, hσ]
    rfl
  have w259957 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have w240723 : ∀ n : w054800 m → Fin g → ℤ,
      w694571 (fun s => n (w027897 σ m s)) = w694571 n := by
    intro n
    simp only [w694571, w804311 σ w259957 m n]
    exact Equiv.sum_comp (w027897 σ m)
      (fun s => Matrix.of fun j l => w445027 n s j * w445027 n s l)
  have hz : ∀ n : w054800 m → Fin g → ℤ,
      w500513 (fun s => n (w027897 σ m s)) = w500513 n := by
    intro n
    have w838317 : ∀ s : w054800 (Finsupp.equivMapDomain (w800507 σ) m),
        w986586 s.1 = w986586 (w027897 σ m s).1 := fun s => by
      rw [w584700 σ m s, w008854]
    simp only [w500513, w804311 σ w259957 m n, w838317]
    exact Equiv.sum_comp (w027897 σ m)
      (fun s => if w986586 s.1 then w445027 n s else 0)
  have hw : ∀ n : w054800 m → Fin g → ℤ,
      w989072 (fun s => n (w027897 σ m s)) = w989072 n := by
    intro n
    unfold w989072
    refine Fintype.prod_equiv (w027897 σ m) _ _ fun s => ?_
    rw [w804311 σ w259957 m n s]
    conv_lhs => rw [w584700 σ m s]
    exact w085580 σ (w445027 n (w027897 σ m s)) _
  let E : {n : w054800 m → Fin g → ℤ // w694571 n = A ∧ w500513 n = v} ≃
      {n : w054800 (Finsupp.equivMapDomain (w800507 σ) m) → Fin g → ℤ //
        w694571 n = A ∧ w500513 n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (w027897 σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ w694571 (fun s => n (w027897 σ m s)) = A ∧
        w500513 (fun s => n (w027897 σ m s)) = v
      rw [w240723, hz]
  have : Finite {n : w054800 m → Fin g → ℤ //
      w694571 n = A ∧ w500513 n = v} :=
    ((w829021 hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : w054800 m → Fin g → ℤ //
      w694571 n = A ∧ w500513 n = v}
  unfold w724644
  rw [← Equiv.tsum_eq E (fun n => (w989072 n.1 : ℂ) * w905437 n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (w027897 σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← w391931 hM φ k hφ σ hσ m n.1]
  ring

private theorem w388506 (hM : 0 < M)
    (h : w302764 g M) : w342372 g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (w138445 σ (w566588 M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [w779848] at hs
  have hc : ∀ w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      w800728 (w138445 σ (w566588 M k) (Q.map (φ : ℂ →+* ℂ))) w294945.1 w294945.2 =
        φ (w800728 Q w294945.1 w294945.2) := by
    intro w294945
    rw [w544887,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, w800728, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, w826564 hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem w925190 (g M : ℕ) (hM : 0 < M) :
    w342372 g M hM :=
  w388506 hM w795088

end w439130.w611278
