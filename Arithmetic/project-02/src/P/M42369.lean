import P.M83913
import P.M81413
import P.M61021

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w419262

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def w796543 (C : w569116 R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def w252617 (C : w569116 R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem w339672 (C : w569116 R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem w191761 {C : w569116 R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : w796543 C t ∈ C.ring :=
  C.ring.add_mem (w339672 C _) (C.ring.sum_mem fun _ _ => w806388 _ _ (w339672 C _))

theorem w614830 {C : w569116 R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : w252617 C u ∈ C.ring :=
  C.ring.add_mem (w339672 C _) (C.ring.sum_mem fun _ _ => w806388 _ _ (w339672 C _))

private theorem w592163 {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : w371391 k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    w371391 k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem w672114 {C : w569116 R g} (hC : C.v225906) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [w882896.w118323 hC (w882896.w085664 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem w919705 {C : w569116 R g} (hC : C.v225906) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    w371391 (4 * g + 1) (w796543 C t) :=
  w592163 _ _ (fun j : Fin (4 * g + 1) => C.f j) (w882896.w887295 hC (by omega))
    fun j _ => w672114 hC (by omega) j.2

theorem w618002 {C : w569116 R g} (hC : C.v225906) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    w371391 (4 * g) (w252617 C u) :=
  w592163 _ _ (fun j : Fin (4 * g) => C.f j) (w882896.w887295 hC (by omega))
    fun j _ => w672114 hC (by omega) j.2

theorem w456028 {R' : Type} [CommRing R'] (ρ : R →+* R') (C : w569116 R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (w796543 C t).map ρ = w796543 (C.map ρ) t := by
  rw [← BaseChange.v907323, w796543, w796543, map_add, map_sum]
  simp only [BaseChange.v907323, BaseChange.v916809, map_natCast]
  rfl

theorem w288307 {R' : Type} [CommRing R'] (ρ : R →+* R') (C : w569116 R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (w252617 C u).map ρ = w252617 (C.map ρ) u := by
  rw [← BaseChange.v907323, w252617, w252617, map_add, map_sum]
  simp only [BaseChange.v907323, BaseChange.v916809, map_natCast]
  rfl

theorem w731004 {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.v938832 ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.v907323, w752861, BaseChange.w611220]
    · intro i
      fin_cases i <;> simp [BaseChange.v907323]
  exact RingHom.congr_fun h P

theorem w598414 {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : w707149 a b y z F) :
    w707149 a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← w731004, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem w510329 {a : ℕ} {y : R⸨X⸩} (hy : w371391 a y) (p : ℕ) : w371391 (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact w882896.w558704 ih hy

private theorem w372781 {a b W : ℕ} {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [w752861, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (w882896.w558704 (w510329 hy (m 0)) (w510329 hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem w148011 {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : w371391 a y) (hz : w371391 b z) (hF : w707149 a b y z F) :
    w371391 ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have w382075 : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine w372781 hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have w860464 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, w860464]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := w510329 hz (a - 1)
  have w000881 : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, w000881, HahnSeries.coeff_add, w382075 _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, w000881, HahnSeries.coeff_add, w382075 _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end w439130.w705092.w541206.w419262
