import P.M90466

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w840427
open _root_.NumberField Matrix Function

theorem w012375 (q : Nat.Primes) (x : ℚ) : w322274.w440787 (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem w307759 (w727006 : w322274.v131027.w110534) (w : Option Nat.Primes) (x y : ℚ) :
    w322274.w440787 w (x * y) = w322274.w440787 w x * w322274.w440787 w y := by
  rw [← w727006.1, ← w727006.1, ← w727006.1, map_mul]

theorem w997271 (w727006 : w322274.v131027.w110534) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < w322274.w440787 w x := by
  rw [← w727006.1]
  exact AbsoluteValue.pos _ hx

theorem w343477 (w727006 : w322274.v131027.w110534) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (w322274.w440787 (some q) x)).Finite :=
  (w727006.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem w270738 (w727006 : w322274.v131027.w110534) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (w322274.w440787 (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (w322274.w440787 (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, w012375]
    · exact w343477 w727006 h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem w402326 (w727006 : w322274.v131027.w110534) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (w322274.w440787 (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (w727006.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (w322274.w440787 w x)) (w343477 w727006 hx)] at h
  have h0 : w322274.w440787 none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def w936736 {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (w322274.w440787 (some q) (j (J q))) - if ∃ k, w322274.w440787 (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem w777518 {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = w322274.w440787 (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    w439130.V.w449595 j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        w936736 j u J q := by
  classical
  unfold w439130.V.w449595 w936736
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def w314149 (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def w239883 (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ w314149 M x, q

theorem w963277 {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ w314149 M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem w444816 {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ w314149 M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem w665735 (M : ℕ) (x : ℚ) : 0 < w239883 M x :=
  Finset.prod_pos fun _ hq => (w963277 hq).1.pos

theorem v150396 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ w239883 M x) :
    q ∈ w314149 M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (w963277 hp).1).1 hqp]

theorem w628322 {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ w314149 M x) :
    padicNorm q (w239883 M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (w963277 h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (w314149 M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (w963277 (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [w239883, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem w093919 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / w239883 M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ w314149 M x
  · have h := w963277 hS
    rw [w628322 hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ w239883 M x := fun h => hS (v150396 hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem w440866 {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem w096060 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, v015178 μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have w477261 : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, w082701, w814996, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, w814996, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => w082701 (e k).2
    choose I hI using hmem
    have w382661 : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 w382661)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w477261)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem w545787 {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (w300727 : (Fin s → ℚ) → Fin C) (h : ∀ I, v015178 μ I = 0) :
    ∃ v v', v ≠ v' ∧ w300727 v = w300727 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      w306930 M f μ (v - v') := by
  obtain ⟨v₀, hv₀, w754743⟩ := w096060 μ h
  obtain ⟨t, t', w654578, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => w300727 (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => w654578 (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, w754743, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, w754743, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def w928602 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem w907872 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (w928602 μ I).det = v015178 μ I := rfl

theorem w983533 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : v015178 μ I₀ ≠ 0)
    (hmax : ∀ I, |v015178 μ I| ≤ |v015178 μ I₀|) (φ : Φ) (k : Fin s) :
    |((w928602 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (w928602 μ I₀).updateCol k (μ φ) = w928602 μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [w928602]
    · simp [w928602, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((w928602 μ I₀)⁻¹ *ᵥ μ φ) k = v015178 μ (Function.update I₀ k φ) / v015178 μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, w907872, w907872,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem w025795 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : v015178 μ I₀ ≠ 0) (k : Fin s) :
    (w928602 μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = w928602 μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [w928602, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (w928602 μ I₀)
    (by rw [w907872]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem w023106 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    v015178 (fun φ a => r φ * ((w928602 μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((v015178 μ I₀)⁻¹ * v015178 μ J) := by
  have w513829 : (Matrix.of fun a k => ((w928602 μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (w928602 μ I₀)⁻¹ * w928602 μ J := by
    ext a k
    simp [w928602, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((w928602 μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [v015178, h1, w513829, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, w907872,
    w907872]


theorem w802294 (w727006 : w322274.v131027.w110534) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : v015178 μ I₀ ≠ 0)
    (hν : ∀ J, v015178 ν J = (∏ k, ((w239883 M (f (J k)) : ℚ) / D)) *
        ((v015178 μ I₀)⁻¹ * v015178 μ J))
    (J : Nat.Primes → Fin s → Φ) (w513829 : ∀ q, v015178 ν (J q) ≠ 0) (w327726 : ∀ q, v015178 μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (w322274.w440787 (some q) (v015178 ν (J q))) ≤
      w936736 (v015178 μ) (fun I k => f (I k)) J q + -Real.log
          (w322274.w440787 (some q) ((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have w966046 : (M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have w094430 : 0 < M * ∏ k, w239883 M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => w665735 _ _)
  have hP0 : ((M * ∏ k, w239883 M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast w094430.ne'
  have w759487 : v015178 ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀) =
      ((M * ∏ k, w239883 M (f (J q k)) : ℕ) : ℚ) * v015178 μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (w322274.w440787 (some q)) w759487
  rw [w307759 w727006 (some q) (v015178 ν (J q)), w307759 w727006 (some q) _ (v015178 μ (J q))] at habs
  have ha := w997271 w727006 (some q) (w513829 q)
  have hx := w997271 w727006 (some q) w966046
  have hb := w997271 w727006 (some q) (w327726 q)
  have hp := w997271 w727006 (some q) hP0
  have w463900 := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at w463900
  have w011886 : Real.log (w322274.w440787 (some q) ((M * ∏ k, w239883 M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (w322274.w440787 (some q) (v015178 μ (J q))) ≤ w936736 (v015178 μ)
          (fun I k => f (I k)) J q := by
    unfold w936736
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, w239883 M (f (J q k)) := by
        by_cases w780477 : (q : ℕ) ∣ M
        · exact w780477.mul_right _
        · have hmem : (q : ℕ) ∈ w314149 M (f (J q k)) :=
            w444816 (hf _) hq w780477 (fun h1 => hk (by rw [w012375, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ w239883 M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => w239883 M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := w440866 hq hdvd
      have h3 : Real.log (w322274.w440787 (some q) ((M * ∏ k, w239883 M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [w012375]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (w322274.w440787 (some q)
        ((M * ∏ k, w239883 M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [w012375]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem w704986 (w727006 : w322274.v131027.w110534) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = w322274.w440787 (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : v015178 μ I₀ ≠ 0)
    (hν : ∀ J, v015178 ν J = (∏ k, ((w239883 M (f (J k)) : ℚ) / D)) *
        ((v015178 μ I₀)⁻¹ * v015178 μ J))
    {V : ℝ} (hV : w289413 f μ V) (J : Nat.Primes → Fin s → Φ) (w513829 : ∀ q, v015178 ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (w322274.w440787 (some q) (v015178 ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have w327726 : ∀ q, v015178 μ (J q) ≠ 0 := fun q h0 => w513829 q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have w966046 : (M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (w777518 e he (v015178 μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => w327726 (e w))
  have w554964 : (support fun q => w936736 (v015178 μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (w322274.w440787 (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => w270738 w727006 (fun β => f (β k)) J
    refine ((w270738 w727006 (v015178 μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, w322274.w440787 (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (w997271 w727006 _ (hf _)) (hno.2 k)
    exact hq (by simp only [w936736, if_neg hk, hno.1, sub_zero])
  have w602613 : (support fun q : Nat.Primes => -Real.log
      (w322274.w440787 (some q) ((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀))).Finite :=
    (w343477 w727006 w966046).subset fun q hq => by simpa [mem_support] using hq
  have w345303 : Real.log |(((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(v015178 μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(v015178 μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (w322274.w440787 (some q) (v015178 ν (J q)))
      ≤ ∑ᶠ q, (w936736 (v015178 μ) (fun I k => f (I k)) J q +
          -Real.log (w322274.w440787 (some q) ((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => w802294 w727006 f hf μ ν hM hD I₀ hm hν J w513829 w327726 q
        · exact w270738 w727006 (v015178 ν) J
        · exact (w554964.union w602613).subset (support_add _ _)
    _ = ∑ᶠ q, w936736 (v015178 μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (w322274.w440787 (some q) ((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀)) := by
        apply finsum_add_distrib
        · exact w554964
        · exact w602613
    _ = ∑ᶠ q, w936736 (v015178 μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * v015178 μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, w402326 w727006 w966046, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [w345303]
        linarith

end w403962.w179356.w840427

namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
open Matrix w840427

theorem w500408 : w840427 := by
  classical
  intro w473136 w727006 dual s Φ _ f μ V M ρ C w300727 hf hM hV hC
  by_cases w795580 : ∀ I, v015178 μ I = 0
  · exact w545787 f μ M ρ C w300727 w795580
  push_neg at w795580
  obtain ⟨I₁, hI₁⟩ := w795580
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |v015178 μ I|
  have hm : v015178 μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := w473136
  set D : ℕ := ∏ φ, w239883 M (f φ) with hD
  have w348293 : 0 < D := Finset.prod_pos fun φ _ => w665735 _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast w348293.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (w239883 M (f φ) : ℚ) / D *
      ((w928602 μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have w329500 : ∀ J, v015178 ν J = (∏ k, ((w239883 M (f (J k)) : ℚ) / D)) *
      ((v015178 μ I₀)⁻¹ * v015178 μ J) :=
    fun J => w023106 μ I₀ (fun φ => (w239883 M (f φ) : ℚ) / D) J
  have w477261 : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (w239883 M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (w665735 _ _).ne'
    have hdvd : w239883 M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => w239883 M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / w239883 M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, w025795 μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', w005232⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) w477261
    fun J w513829 => w704986 w727006 e he f hf μ ν hM w348293 I₀ hm w329500 hV J w513829
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have w995993 : ∀ y φ, (w y ᵥ* (w928602 μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((w928602 μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have w378662 : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast w348293) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log w378662]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC w378662
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', w315725, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), w300727 (w y ᵥ* (w928602 μ I₀)⁻¹))) hcard
  have w754823 : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have w446455 : w300727 (w y ᵥ* (w928602 μ I₀)⁻¹) = w300727 (w y' ᵥ* (w928602 μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have w547274 : ∀ y k, (w y ᵥ* (w928602 μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [w995993, w025795 μ hm, dotProduct_single, mul_one]
  have w700477 : ∀ y φ, |(w y ᵥ* (w928602 μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [w995993, dotProduct]
    calc |∑ k, w y k * ((w928602 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((w928602 μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast w348293)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((w928602 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (w983533 μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (w928602 μ I₀)⁻¹, w y' ᵥ* (w928602 μ I₀)⁻¹,
    fun heq => w315725 (funext fun k => Fin.ext ?_), w446455, fun φ => ⟨w700477 y φ, w700477 y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [w547274, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := w005232 _ _ w754823 φ
    have hc0 : (w239883 M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (w665735 _ _).ne'
    have heq : (w y ᵥ* (w928602 μ I₀)⁻¹ - w y' ᵥ* (w928602 μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / w239883 M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, w995993, w995993, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact w093919 hq t

end w403962.w179356
