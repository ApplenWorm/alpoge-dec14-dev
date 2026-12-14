import P.M72587
import P.M42316

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w560388.w846893.w360855 (w556696)

namespace w720693

section w738162
variable {K : Type} [Field K]

theorem w029576 {σ : Type} (j : ℕ) (x : MvPolynomial σ K) :
    ((j : MvPolynomial σ K) * x).totalDegree ≤ x.totalDegree := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) j]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

theorem v560693 {σ : Type} (x y : MvPolynomial σ K) (N d : ℕ) (hx : x.totalDegree ≤ d)
    (hy : y.totalDegree ≤ d) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ N * d ∧ x ^ N = y ^ N + (x - y) * Q := by
  refine ⟨∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_pow x i).trans (Nat.mul_le_mul_left i hx)
    have h2 := (totalDegree_pow y (N - 1 - i)).trans (Nat.mul_le_mul_left (N - 1 - i) hy)
    have h3 : i * d + (N - 1 - i) * d ≤ N * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := geom_sum₂_mul x y N
    linear_combination (-1 : MvPolynomial σ K) * this

theorem w298428 {σ : Type} (f : MvPolynomial (Fin 2) K) (u w y : MvPolynomial σ K) (hu : u.totalDegree ≤ 1)
    (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ f.totalDegree ∧
      aeval ![u, y] f = aeval ![w, y] f + (u - w) * Q := by
  classical
  have key : ∀ (m : Fin 2 →₀ ℕ) (c : K), ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ m 0 + m 1 ∧
      aeval ![u, y] (monomial m c) = aeval ![w, y] (monomial m c) + (u - w) * Q := by
    intro m c
    obtain ⟨Q, hQ, e⟩ := v560693 u w (m 0) 1 hu hw
    refine ⟨C c * Q * y ^ m 1, ?_, ?_⟩
    · have h1 := (totalDegree_pow y (m 1)).trans (Nat.mul_le_mul_left (m 1) hy)
      have h2 := totalDegree_mul (C c * Q) (y ^ m 1)
      have h3 := totalDegree_mul (C c) Q
      rw [totalDegree_C] at h3
      omega
    · simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, algebraMap_eq]
      rw [e]
      ring
  choose Q hQ e using key
  have w795580 : ∀ m ∈ f.support, m 0 + m 1 ≤ f.totalDegree := fun m hm => by
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  refine ⟨∑ m ∈ f.support, Q m (f.coeff m), (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun m hm => (hQ m _).trans (w795580 m hm)), ?_⟩
  have hs : ∀ v : Fin 2 → MvPolynomial σ K, aeval v f = ∑ m ∈ f.support, aeval v (monomial m (f.coeff m)) := by
    intro v
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => e m _

def w381272 (j : ℕ) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 1 - C (j : K) * X 0, X 0] h

theorem w289082 (j : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : w381272 j h ≠ 0 := by
  intro e
  apply h0
  have hc : (aeval ![X 1, X 0 + C (j : K) * X 1]).comp (aeval ![X 1 - C (j : K) * X 0, X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have := DFunLike.congr_fun hc h
  rw [AlgHom.comp_apply, AlgHom.id_apply] at this
  unfold w381272 at e
  rw [e, map_zero] at this
  exact this.symm

theorem w620468 (j : ℕ) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (w381272 j h).IsHomogeneous δ := by
  have h1 : (X 1 - C (j : K) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    have hc := (isHomogeneous_C (Fin 2) (j : K)).mul (isHomogeneous_X K (0 : Fin 2))
    rw [zero_add] at hc
    exact (isHomogeneous_X K (1 : Fin 2)).sub hc
  have hg : ∀ i, (![X 1 - C (j : K) * X 0, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact h1
    · exact isHomogeneous_X K (0 : Fin 2)
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) ![X 1 - C (j : K) * X 0, X 0]
    (fun r => isHomogeneous_C _ r) hg
  rw [one_mul] at this
  unfold w381272
  rw [aeval_def]
  exact this

end w738162

section Identity
variable {K : Type} [Field K]

theorem w212508 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem w145294 (j δ G N : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hG : G ≤ N) : ∃ A₁ A₂ : MvPolynomial (Fin 6) K, A₁.totalDegree ≤ 2 * N ∧ A₂.totalDegree ≤ 2 * N + δ - G ∧
      X 2 ^ δ * (X 3 * X 2 + X 4 * X 1) ^ N =
        aeval ![X 2 - C (j : K) * X 1, X 1] h * A₁ + X 2 ^ G * A₂ := by
  have key : ∀ r : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous N ∧ q₂.IsHomogeneous (N + δ - G) ∧
      (r ≤ N → X 1 ^ δ * (X 1 ^ r * X 0 ^ (N - r)) = w381272 j h * q₁ + X 1 ^ G * q₂) := by
    intro r
    by_cases hr : r ≤ N
    · have hF : (X 1 ^ r * X 0 ^ (N - r) : MvPolynomial (Fin 2) K).IsHomogeneous N := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) r).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (N - r))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := w556696 (w289082 j h0) (w620468 j hh) hF hG
      exact ⟨q₁, q₂, h₁, h₂, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hr⟩
  choose q₁ q₂ h₁ h₂ e using key
  set ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K := rename ![(1 : Fin 6), 2] with hψ
  have w800729 : ψ (w381272 j h) = aeval ![X 2 - C (j : K) * X 1, X 1] h := by
    have hc : ψ.comp (aeval ![X 1 - C (j : K) * X 0, X 0]) = aeval ![X 2 - C (j : K) * X 1, X 1] := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hψ]
    exact DFunLike.congr_fun hc h
  have hwt : ∀ r ≤ N, ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))).totalDegree ≤ N := by
    intro r hr
    refine (w029576 _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X_pow, totalDegree_X_pow]
    omega
  refine ⟨∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₁ r),
    ∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₂ r),
    ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₁ r)).totalDegree ≤ N := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (w212508 (h₁ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₂ r)).totalDegree ≤ N + δ - G := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (w212508 (h₂ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · rw [← w800729, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have w485201 := congrArg ψ (e r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    simp only [map_mul, map_add, map_pow, hψ, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at w485201
    rw [← hψ] at w485201
    simp only [mul_pow]
    linear_combination ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))) * w485201

theorem w928650 (j δ k G : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ k) : ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Fin 6) K, Q₁.totalDegree ≤ 2 * G + 3 * k ∧
      Q₂.totalDegree ≤ 2 * G + 3 * k ∧ Q₃.totalDegree ≤ 2 * G + 3 * k ∧ Q₄.totalDegree ≤ 2 * G + 3 * k ∧
      X 2 ^ k * X 5 ^ (G + k) = rename ![(0 : Fin 6), 1] h * Q₁ + X 2 ^ G * Q₂ +
        (X 2 - X 0 - (j : MvPolynomial (Fin 6) K) * X 1) * Q₃ + (X 5 - X 3 * X 2 - X 4 * X 1) * Q₄ := by
  set N := G + k with hN
  have hL : (X 3 * X 2 + X 4 * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have w888333 : (X 5 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by rw [totalDegree_X]; omega
  obtain ⟨w141995, w723505, eA⟩ := v560693 (X 5) (X 3 * X 2 + X 4 * X 1) N 2 w888333 hL
  obtain ⟨A₁, A₂, hA₁, hA₂, eB⟩ := w145294 (K := K) j δ G N h0 hh (by omega)
  have hu : (X 2 - C (j : K) * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  obtain ⟨D, hD, w121947⟩ := w298428 h (X 2 - C (j : K) * X 1) (X 0) (X 1) hu (by rw [totalDegree_X])
    (by rw [totalDegree_X])
  have w994600 : (rename ![(0 : Fin 6), 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K) =
      aeval ![X 0, X 1] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hj : (C (j : K) : MvPolynomial (Fin 6) K) = (j : MvPolynomial (Fin 6) K) := map_natCast C j
  have w568829 : (X 2 : MvPolynomial (Fin 6) K) ^ k = X 2 ^ (k - δ) * X 2 ^ δ := by
    rw [← pow_add]
    congr 1
    omega
  have w706330 : D.totalDegree ≤ δ := hD.trans (w212508 hh)
  refine ⟨X 2 ^ (k - δ) * A₁, X 2 ^ (k - δ) * A₂, X 2 ^ (k - δ) * D * A₁, X 2 ^ k * w141995, ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_mul (X 2 ^ (k - δ) : MvPolynomial (Fin 6) K) D
    rw [totalDegree_X_pow] at this
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · rw [DFunLike.congr_fun w994600 h]
    rw [hj] at eB w121947
    linear_combination (X 2 ^ k : MvPolynomial (Fin 6) K) * eA + X 2 ^ (k - δ) * eB +
      (X 2 ^ (k - δ) * A₁) * w121947 + (X 3 * X 2 + X 4 * X 1) ^ N * w568829

end Identity

section w090445
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open w357961.w080701 (w702044)

theorem w497118 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : w090445 p n ι}
    (hQ : Q ∈ w271546 p (fun _ : ι => n) (w702044 p) ω γ) : Q ∈ w271546 p (fun _ : ι => n) (w702044 p) ω γ' :=
  (w606670 (p := p)).2 fun a ha => ((w606670 (p := p)).1 hQ a ha).trans h

theorem w744804 (hn : 0 < n) {ι : Type} (l : ι) :
    w199037 p (fun _ : ι => n) (w702044 p) (X l) = X (σ := v973332 (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [w199037, aeval_X]
  simp only [w317477, WittVector.coeff_mk, dif_pos hn]

theorem w001762 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : v973332 (fun _ : ι => n)) (w573381 : v.1.2 = 0) :
    v957260 p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, nsmul_eq_mul, Nat.cast_pow, w573381, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem w786542 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    w199037 p (fun _ : ι => n) (w702044 p) (X l) ∈ w271546 p (fun _ : ι => n) (w702044 p) ω (ω l) := by
  classical
  let v : v973332 (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : v129527 (w702044 p) (fun _ : ι => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [w744804 hn]
  refine (w606670 (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : v129527 (w702044 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (w001762 hn ω _ rfl).le

theorem w874039 {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w702044 p)) (map (Int.castRingHom (v608917 p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem w999827 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

theorem w928662 {ι : Type} (f : MvPolynomial ι ℤ) : w899055 p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (w702044 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (w090445 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (w090445 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (fun _ : ι => n) (w702044 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (w090445 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (eval₂Hom (Int.castRingHom _) (w317477 p (fun _ : ι => n) (w702044 p)))) := by
    refine w999827 fun l => ?_
    simp [w199037, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom, iterateFrobenius_def,
    WittVector.constantCoeff_apply] at this
  rw [w899055, symbol]
  exact this

theorem w762274 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    w899055 p n (r j) ∈ w783971 p (w702044 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : v973332 (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : v129527 (w702044 p) (fun _ : κ => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 : v957260 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := w001762 hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · rw [w928662]
    simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

theorem w206469 {ι σ : Type} (g : σ → w090445 p n ι) (hg : ∀ i, g i ∈ w271546 p (fun _ : ι => n) (w702044 p) 1 1)
    (f : MvPolynomial σ (w702044 p)) {d : ℕ} (hf : f.totalDegree ≤ d) :
    aeval g f ∈ w271546 p (fun _ : ι => n) (w702044 p) 1 d := by
  classical
  have w728137 : ∀ (m : σ →₀ ℕ) (s : Finset σ),
      ∏ i ∈ s, g i ^ m i ∈ w271546 p (fun _ : ι => n) (w702044 p) 1 (∑ i ∈ s, (m i : ℝ)) := by
    intro m s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      refine (w606670 (p := p)).2 fun a ha => ?_
      have ha0 : a = 0 := by
        by_contra h'
        exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
      subst ha0
      simp [v957260]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have := w539713 (hg a) (m a)
      rw [mul_one] at this
      exact w294710 this ih
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w497118 ?_ (w728137 m m.support))
  have := (le_totalDegree hm).trans hf
  have e : (∑ i ∈ m.support, (m i : ℝ)) = ((m.sum fun _ e => e : ℕ) : ℝ) := by
    rw [Finsupp.sum, Nat.cast_sum]
  rw [e]
  exact_mod_cast this

end w090445

end w720693

open w720693 in
theorem w275215 : w720693 := by
  intro p _ n k k₁ k' G j δ ι κ x i₀ i₁ ρ u e τ γ Ω W h hn h0 hh hδ hk' w150613 w784983 hu he w976298 hγ hyp
  classical
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hQ₁, hQ₂, w769016, w668474, eq⟩ := w928650 (K := w080701.w702044 p) j δ k G h0 hh hδ
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 → w090445 p n ι, g = fun i => w199037 p (fun _ : ι => n) (w080701.w702044 p) (X (x i)) :=
    ⟨_, rfl⟩
  have hg1 : ∀ i, g i ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 1 := fun i => by
    rw [hg]
    simpa using w786542 (p := p) hn 1 (x i)
  have hX : w899055 p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      w899055 p n Ω * aeval g (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (w080701.w702044 p)) := by
    simp [w899055, hg, mul_assoc]
  have hH : aeval g (rename ![(0 : Fin 6), 1] h) =
      w199037 p (fun _ : ι => n) (w080701.w702044 p) (rename ![x 0, x 1] h) := by
    rw [aeval_rename]
    have hc : (w199037 p (fun _ : ι => n) (w080701.w702044 p)).comp (rename ![x 0, x 1]) =
        aeval (g ∘ ![(0 : Fin 6), 1]) := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hg]
    exact (DFunLike.congr_fun hc h).symm
  have hR₀ : aeval g (X 2 - X 0 - (j : MvPolynomial (Fin 6) (w080701.w702044 p)) * X 1) = w899055 p n (ρ i₀) := by
    rw [w150613]
    simp [w899055, hg]
  have hR₁ : aeval g (X 5 - X 3 * X 2 - X 4 * X 1 : MvPolynomial (Fin 6) (w080701.w702044 p)) = w899055 p n (ρ i₁) := by
    rw [w784983]
    simp [w899055, hg]
  have hsplit : w899055 p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      w899055 p n Ω * w199037 p (fun _ : ι => n) (w080701.w702044 p) (rename ![x 0, x 1] h) * aeval g Q₁ +
        g 2 ^ G * (w899055 p n Ω * aeval g Q₂) + w899055 p n (ρ i₀) * (w899055 p n Ω * aeval g Q₃) +
        w899055 p n (ρ i₁) * (w899055 p n Ω * aeval g Q₄) := by
    rw [hX, eq]
    simp only [map_add, map_mul, map_pow, aeval_X]
    rw [hH, hR₀, hR₁]
    ring
  unfold w793878 at hyp ⊢
  simp only [← w874039] at hyp ⊢
  set N₀ := w783971 p (w080701.w702044 p) n k' (fun i => symbol p n (ρ i))
  set N₁ := null (φ := Unit) p (w080701.w702044 p) n k' (fun i => symbol p n (ρ i)) τ γ
    (fun j _ => w199037 p (fun _ : ι => n) (w080701.w702044 p) (X (u j)) ^ e j) 1
  have w578897 : (1 : ℕ) ≤ k' := by omega
  have w387830 : ∀ Q : MvPolynomial (Fin 6) (w080701.w702044 p), Q.totalDegree ≤ 2 * G + 3 * k →
      w899055 p n Ω * aeval g Q ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k' := fun Q hQ =>
    w497118 (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega))
      (w294710 w976298.1 (w206469 g hg1 Q hQ))
  have w424931 : ∀ P, P ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k' →
      P ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) τ (γ 1) →
      P ∈ (Submodule.span (w080701.w702044 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁) * w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k' →
      P ∈ null (φ := Unit) p (w080701.w702044 p) n k' (fun i => symbol p n (ρ i)) τ γ
        (fun j _ => w199037 p (fun _ : ι => n) (w080701.w702044 p) (X (u j)) ^ e j) 2 := by
    intro P h1 h2 h3
    have hU : w199037 p (fun _ : ι => n) (w080701.w702044 p) (X (u 1)) ^ e 1 = g 2 ^ G := by rw [hu, he, hg]
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simpa only [hU] using h3
  refine w424931 _ ?_ ?_ ?_
  · rw [hX]
    have := w206469 g hg1 (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (w080701.w702044 p))
      (d := k + (G + k)) ((totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]))
    exact w497118 (by push_cast; exact_mod_cast (show k₁ + (k + (G + k)) ≤ k' by omega)) (w294710 w976298.1 this)
  · have ha := w539713 (w786542 (p := p) hn τ (x 2)) k
    have hM := w539713 (w786542 (p := p) hn τ (x 5)) (G + k)
    have := w294710 (w294710 w976298.2 ha) hM
    simp only [w899055, map_mul, map_pow, map_X] at this ⊢
    refine w497118 ?_ this
    push_cast
    linarith
  · rw [hsplit]
    have w209012 : N₀ ≤ Submodule.span (w080701.w702044 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right.trans le_sup_left
    have hS₁ : N₁ ≤ Submodule.span (w080701.w702044 p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · have hmul : w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k₁ *
          w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 ((2 * G + 3 * k : ℕ) : ℝ) ≤
          w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k' :=
        Submodule.mul_le.2 fun a ha b hb =>
          w497118 (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega)) (w294710 ha hb)
      have := Submodule.mul_mem_mul hyp (w206469 g hg1 Q₁ hQ₁)
      rw [mul_assoc] at this
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (sup_le w209012 hS₁ ha) (hmul hb)) this
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (w387830 Q₂ hQ₂)
    · exact Submodule.mul_mem_mul (w209012 (w762274 hn k' w578897 ρ i₀)) (w387830 Q₃ w769016)
    · exact Submodule.mul_mem_mul (w209012 (w762274 hn k' w578897 ρ i₁)) (w387830 Q₄ w668474)

end w439130.Flat
