import P.M41134
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def w512735 {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (v129527 K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem w137541 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (v129527 K fun _ : ι => m + 1) →+* S) (e : v129527 K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (w317477 p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [w776332, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [w512735, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem w066471 [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : v129527 K fun _ : Fin N
    => m + 1)
    (w768082 : Submodule K (v129527 K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (w223327 p K m N y a)
        Q ∈ w768082)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m))
        Q).coeff α ∈ w768082 := by
  set G := ev K (fun _ : Fin N => m + 1) (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := v129527 K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (w223327 p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := w968919 (K := K)
      ((aeval (R := v129527 K fun _ : ι => m + 1) fun v => (C (x v) : v129527 K fun _ : ι => m +
          1)).restrictScalars K)
      (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have w167635 : w300491.map (((aeval (R := v129527 K fun _ : ι => m + 1) fun v => (C (x v) : v129527 K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (v129527 K fun _ : ι => m + 1) →ₐ[K] v129527 K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (v129527 K fun _ : ι => m + 1) →+* v129527 K fun _ : ι => m + 1)
        (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m)) =
          w223327 p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [w300491.map, w137541 p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [w223327]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, w167635]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff w768082 (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have w000881 : ∀ x, eval x H = φ (aeval (R := v129527 K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have w728137 : (∏ i ∈ d.support, (C (x i) : v129527 K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, w728137, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have w152520 : H = 0 := MvPolynomial.funext fun x => by
    rw [w000881, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, w152520]
  simp

theorem w650274 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : v129527 K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ w271546 p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, w548559.w265716 (w548559.w178168 (v129527 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m) i) := by
    intro i
    unfold w776332
    refine w548559.w265716.v078602 fun b _ => (w548559.w265716.mul (δ := 0) ?_ ?_).v712382 (add_zero 1)
    · intro j _
      simp only [w512735, WittVector.coeff_mk]
      convert w548559.w901833 (R := v129527 K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact w548559.w789809 _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := w566167 (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (w548559.w178168 (v129527 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (w548559.w957124 _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact w548559.w789809 _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (w606670.1 hQ) a ha
      rw [w723958] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (w731930 p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((w731930 p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (w548559.w731466.1 hmem) α hα
  rw [w548559.w891024] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section w712526
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def w779209 (σ : Type) : w548559.w560912 (MvPolynomial σ (v129527 K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem w643595 (σ : Type) : Monotone (w779209 p K ι m σ).F :=
  fun _ _ hxy _ hP β => w548559.w957124 (R := K) _ hxy (hP β)

theorem w686022 {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (v129527 K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (w779209 p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (w779209 p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (v129527 K fun _ : ι => m + 1)) r ∈ (w779209 p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact w548559.w789809 _ _
    · exact zero_mem _
  have h := w548559.w560912.w380315 (R := K) (w779209 p K ι m σ) (w643595 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem w844290 {P : v129527 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ w271546 p (fun _ : ι => m + 1) K 1 γ := by
  refine w606670.2 fun μ hμ => ?_
  have h1 := (w548559.w731466.1 hP) μ hμ
  rw [w548559.w891024] at h1
  have h2 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (w502878 (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [w502878]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : v957260 p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end w712526

theorem w781575 : w168927 := by
  intro p _ K _ _ ι _ _ N m y Q γ w768082 hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (v129527 K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have w592256 : ev K (fun _ : Fin N => m + 1) (w776332 p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (w776332 p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (w480998 fun i => ?_) Q
    simp only [w776332, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (w776332 p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := v129527 K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m))
            Q) := by
    have h := w968919 (K := K) ((aeval (R := v129527 K fun _ : ι => m + 1) f).restrictScalars K)
      (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have w167635 : w300491.map (((aeval (R := v129527 K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (v129527 K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (v129527 K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (v129527 K fun _ : ι => m + 1) →+* MvPolynomial σ (v129527 K fun _ :
              ι => m + 1))
        (w776332 p K (Fin (N - 1) × ℕ) m N y (w512735 p K m)) =
          w776332 p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [w300491.map, w137541 p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, w167635]
  have w369937 : ∀ v, f v ∈ (w779209 p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with w573381
    · exact ha v.1 v.2 w573381 β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [w592256, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (w066471 p K m y Q w768082 hNN α) ?_
  refine w844290 p K ι m (w686022 p K ι m σ c f w369937 α β) ?_
  have hw := w650274 p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end w403962.w560503
