import P.M82947
import P.M04365
import P.M11848

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961
open w357961.w080701 (w702044)

section Derivative
variable {R : Type} [CommRing R]

def w592945 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def w422144 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * w592945 0 G + C (MvPolynomial.C β) * w592945 1 G + C lam * derivative G

theorem w708896 {K : Type} [Field K] (G : (w387038 K)[X]) (α β : K) (lam : w387038 K) : w422144 G α β lam = w900527 G α β lam :=
  rfl

theorem w396644 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (w592945 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [w592945, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem w915386 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (w422144 G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [w422144, Polynomial.coeff_add, Polynomial.coeff_C_mul, w396644, Polynomial.coeff_derivative]

theorem w547681 {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (w422144 G α β lam).map (MvPolynomial.map f) =
      w422144 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, w915386, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem w736480 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem w916418 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem w272433 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (w422144 G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [w915386, hp 0, hp 1, hc0]
  simp

private theorem w624408 {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem w523294 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (w605702 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((w422144 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [w915386]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have w694113 : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have w498175 := hG.hom i (by omega)
    have w417284 := hG.hom (i + 1) (by omega)
    rw [w694113] at w417284
    rw [e1] at w498175
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := w624408 ((MvPolynomial.isHomogeneous_C _ α).mul (w498175.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := w624408 ((MvPolynomial.isHomogeneous_C _ β).mul (w498175.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have w823203 := w624408 (w605702.mul (w417284.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add w823203
  · rw [← w915386, w272433 hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w520482 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : w977590 a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem w560924 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    (v163401 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  w125007 hG (w736480 (w520482 hG))
    (fun i hi => w916418 (w520482 hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem w450414 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (ha : 1 ≤ a)
    {lam : w387038 K} (w605702 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (v163401 G (w900527 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← w708896]
  refine w125007 hG (w523294 (w520482 hG) ha w605702 α β) (fun i hi => ?_)
  refine w272433 (w520482 hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section w991617
variable {F : Type} [Field F] [NumberField F]

private theorem w879285 : house (0 : F) = 0 := by simp [house]

private theorem w909170 {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w879285]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem w656941 (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem w803720 {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem w133091 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem w044210 {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (w909170 s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => w803720 (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem w306361 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := w044210 (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem w721728 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := w656941 (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem w797177 {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := w697161 hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem w198534 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [w697161 (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem w645323 {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w977590 a N w452882) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (w344235 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative w452882).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := w133091 ((i : F) + 1) (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := w721728 (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [w344235 (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [w879285]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem w432915 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [w879285]

theorem w137405 (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact w133091 _ _

theorem w898321 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact w306361 hb hx hy

theorem w500330 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact w044210 s _ hb h

theorem w713205 (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast w721728 (F := F) (n + 1)

theorem w041008 {a N : ℕ} {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w977590 a N w452882) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (w605702 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (w344235 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((w422144 w452882 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have w055743 : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (w452882.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (w452882.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, w432915]
      exact w055743
    · have hmem : m + Finsupp.single k 1 ∈ (w452882.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have w795580 := w198534 hG i hmem
      have w062960 : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at w795580 ⊢ <;> omega
      have h1 := w137405 γ ((w452882.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := w137405 ((w452882.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := w713205 (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast w062960
      linarith [w344235 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (w452882.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := w797177 w605702
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := w500330 lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (w452882.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with w573381
    · rw [mul_comm (w452882.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := w137405 (lam.coeff v) (((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff (m - v))
        have h2 := w137405 ((i : 𝓞 F) + 1) ((w452882.coeff (i + 1)).coeff (m - v))
        have h3 := w713205 (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, w344235 (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [w432915]
        positivity
    · rw [w432915]
      positivity
  rw [w915386, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := w898321 w055743 (hT 0 α hα) (hT 1 β hβ)
  have w578075 := w898321 (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end w991617

section Main

private theorem w366945 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem w050614 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (w702044 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    w200149 σ G = G.map (MvPolynomial.map (w933866.comp σ)) := by
  rw [w200149, Polynomial.map_map]
  congr 1
  ext <;> simp

def w722248 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def w713290 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * w722248 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * w722248 a N + 3)

theorem w905057 {cr : ℕ → ℕ → ℕ → ℕ} (hrk : w026141) (w428092 : w469290) (w240261 : w452964 cr) :
    w827923 (w713290 cr) := by
  intro a N d F _ _ hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  classical
  have w337739 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : w722248 a N = e + D := by rw [w722248, he, hD]
  have w837531 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (w818123 w452882 (derivative w452882)) =
      v163401 (w452882.map (MvPolynomial.map f)) (derivative (w452882.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [w428092 (𝓞 F) K f w452882 (derivative w452882) w736285.monic, Polynomial.derivative_map]
    rfl
  have w723234 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)) =
      v163401 (w452882.map (MvPolynomial.map f)) (w900527 (w452882.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f w359168)) := by
    intro K _ f
    rw [w428092 (𝓞 F) K f w452882 _ w736285.monic, w547681]
    rfl
  have w074095 := w837531 F (algebraMap (𝓞 F) F)
  have w866731 := w723234 F (algebraMap (𝓞 F) F)
  have w979463 := w560924 w166841.form
  have w796297 := w450414 w166841.form w166841.a1 w166841.w605702 (α₁ : F) (β₁ : F)
  rw [hD] at w979463
  rw [he] at w796297
  have w424659 : (w818123 w452882 (derivative w452882)).IsHomogeneous D := w366945 w337739 (by rw [w074095]; exact w979463)
  have w861693 : (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)).IsHomogeneous e :=
    w366945 w337739 (by rw [w866731]; exact w796297)
  have w013128 : w359168.IsHomogeneous (a - 1) := w366945 w337739 w166841.w605702
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have w262360 : 0 ≤ L := by positivity
  have w468168 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := w344235 i m
    linarith
  have w625713 := w240261 a N d F hd w452882 (derivative w452882) L w262360 w736285
    ((Polynomial.natDegree_derivative_le w452882).trans (by rw [w736285.deg]; omega))
    (fun i => (w736480 w736285 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    w468168 (fun i m => by have := w645323 w736285 hΛ w344235 i m; linarith)
  have w607915 := w240261 a N d F hd w452882 (w422144 w452882 α₁ β₁ w359168) L w262360 w736285
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => w272433 w736285 hi.le)
    (fun i => (w523294 w736285 w166841.a1 w013128 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    w468168 (fun i m => by have := w041008 w736285 w166841.a1 w013128 hΛ w344235 w811571 w690522 w005232 i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have w308160 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((w295700 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := w898974 hP k
    rw [hm]
    exact hb m
  set A := w947286 e D (w295700 (w818123 w452882 (derivative w452882))) (w295700 (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)))
    with hA
  have w914168 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, w947286, Matrix.of_apply, w845157, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ w424659 w625713 _
      · rw [w432915]
        exact w308160
    | right j =>
      simp only [hA, w947286, Matrix.of_apply, w845157, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ w861693 w607915 _
      · rw [w432915]
        exact w308160
  obtain ⟨E₁, w371426, w813480, w892445⟩ := hrk d F hd (e + D) (e + D) A l w308160 w914168
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (w295700 (w818123 w452882 (derivative w452882))).coeff D
    with hA₀
  obtain ⟨E₂, w463963, w727542, w206543⟩ := hrk d F hd 1 1 A₀ l w308160 (fun _ _ => hentry _ _ w424659 w625713 D)
  refine ⟨E₁ * E₂, mul_ne_zero w371426 w463963, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have w646646 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have w362347 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have w819175 : 0 ≤ C := by positivity
    have w448414 : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 w362347
        _ = C * (1 + Λ) := by rw [hC]; ring
    have w502370 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have w203211 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : v023688 E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      w813480.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : v023688 E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      w727542.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((w713290 cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [w713290, hS]
      push_cast
      ring
    calc v023688 (E₁ * E₂) ≤ v023688 E₁ + v023688 E₂ := v896959.w291279 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((w713290 cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ w772245 _ h w420040 w004599
    set φp : 𝓞 F →+* w702044 p := w933866.comp σ with w136777
    have w213534 : ((E₁ : ℤ) : w702044 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (w702044 p) p] at h0
      exact w772245 (dvd_mul_of_dvd_left h0 _)
    have w539727 : ((E₂ : ℤ) : w702044 p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (w702044 p) p] at h0
      exact w772245 (dvd_mul_of_dvd_right h0 _)
    have w418967 := w050614 σ w452882
    have w874692 : MvPolynomial.map φp (w818123 w452882 (derivative w452882)) =
        v163401 (w200149 σ w452882) (derivative (w200149 σ w452882)) := by
      rw [w418967]
      exact w837531 (w702044 p) φp
    have w877308 : MvPolynomial.map φp (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)) = v163401 (w200149 σ w452882)
        (w900527 (w200149 σ w452882) (w933866 (σ α₁)) (w933866 (σ β₁)) (w359168.map (w933866.comp σ))) := by
      rw [w418967]
      exact w723234 (w702044 p) φp
    rw [← w874692] at w420040
    rw [← w877308] at w004599
    have w315597 := w424659.map φp
    have w603726 := w861693.map φp
    have w171603 : algebraMap (𝓞 F) F ((w295700 (w818123 w452882 (derivative w452882))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, w582037, w074095, ← w199869 w979463]
      exact w254759
    have w768116 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (w818123 w452882 (derivative w452882))) ≠ 0 := by
      rw [w199869 w315597, ← w582037, Polynomial.coeff_map]
      intro h0
      have hr := w206543 (w702044 p) φp w539727
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using w171603)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have w578897 := w826164 w315597 w768116 w420040
    have w742940 : w295700 (MvPolynomial.map φp (w818123 w452882 (derivative w452882))) ≠ 0 := by
      intro h0
      apply w768116
      rw [w199869 w315597, h0, Polynomial.coeff_zero]
    have hD1 := w257917 (e := e) ((w077864 _).trans w315597.totalDegree_le) w742940
      ((w077864 _).trans w603726.totalDegree_le) (map_dvd w295700 w420040) (map_dvd w295700 w004599)
    have w626069 : A.map φp = w947286 e D (w295700 (MvPolynomial.map φp (w818123 w452882 (derivative w452882))))
        (w295700 (MvPolynomial.map φp (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)))) := by
      rw [hA, w845592, w582037, w582037]
    have hAF : A.map (algebraMap (𝓞 F) F) = w947286 e D
        (w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882))))
        (w295700 (v163401 (w569867 w452882) (w900527 (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, w845592, w582037, w582037, w074095, w866731]
    have hcF : (w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882)))).coeff D ≠ 0 := by
      rw [← w199869 w979463]
      exact w254759
    have w789391 : (w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((w077864 _).trans w979463.totalDegree_le) hcF
    have w169848 : w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have w750152 := w444649 (e := e) w789391 w169848 ((w077864 _).trans w796297.totalDegree_le)
    have hC := w598669 w979463 w796297 w166841.R w169848
    have hrank := w892445 (w702044 p) φp w213534
    rw [w626069, hAF] at hrank
    omega

end Main

end w439130.D
