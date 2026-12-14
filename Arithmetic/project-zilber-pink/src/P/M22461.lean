import Mathlib
import P.M49818
import P.M55075
import P.M07915
import P.M15053
import P.M45638
import P.M35506
import P.M54150
import P.M73073
import P.M36368
import P.M05466
import P.M21857
import P.M51229
import P.M50018
import P.M06492
import P.M96336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w485961

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

theorem w553654 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem w727755 (w089670 : w316281) (j : Fin 10) (c : Fin 10 → ℕ) (P : w028937) :
    bind₁ (w028712 j c) (bind₁ (w381272 j c) P) = P :=
  (w089670 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem w196438 (w089670 : w316281) (j : Fin 10) (c : Fin 10 → ℕ) (P : w028937) :
    bind₁ (w381272 j c) (bind₁ (w028712 j c) P) = P :=
  (w089670 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem w827711 (w089670 : w316281) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : w028937) :
    aeval (fun i => aeval η (w028712 j c i)) (bind₁ (w381272 j c) P) = aeval η P := by
  have h := aeval_bind₁ η (w028712 j c) (bind₁ (w381272 j c) P)
  rw [w727755 w089670] at h
  exact h.symm

theorem w588258 {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : w028937) :
    aeval η (bind₁ (w028712 j c) P) = aeval (fun i => aeval η (w028712 j c i)) P :=
  aeval_bind₁ η (w028712 j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {w871030 : Type} [Field w871030] [CharZero w871030]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → w028937} {η : Fin 10 → w871030} (hG : w802876 z δ ξ m η)
    (P : w028937) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem w064801 {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial w028937) (u : w028937) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem w442375 {R : Type} [CommRing R] (w728383 : Polynomial w028937) (η : Fin 10 → R) (U V : w028937) :
    w853463 w728383 η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (w728383.natDegree + 1),
        w728383.coeff n * U ^ n * V ^ (w728383.natDegree - n)) := by
  simp [w853463, ev, map_sum, map_mul, map_pow]

theorem w610091 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (w178212 y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem w310122 {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → w028937} (hLP : w568816 δ lam mu)
    (ξ x : Fin 10 → F) (w605702 : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext w605702] at h
  exact h.symm

theorem w861565 {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → w028937)
    (w605702 : ∀ i, aeval ξ (lam i) = x i) (P : w028937) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext w605702]

theorem w854021 {F : Type} [Field F] (y q : Fin 5 → F) : aeval (w178212 y q) w085355 = q 0 - y 0 := by
  simp only [w085355, w827330, w171756, map_sub, aeval_X, w178212, Fin.append_left, Fin.append_right]

theorem w670867 {w871030 : Type} [Field w871030] [CharZero w871030] (lam : Fin 10 → w028937) (η : Fin 10 → w871030) :
    w312948 lam η = aeval η (bind₁ lam w085355) := by
  simp [w312948, w656543, w140923, w085355, w827330, w171756]

theorem w892630 {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.w426908 y M) : Core.w426908 y M' := by
  intro i hi
  obtain ⟨G, hG, w795580, hD⟩ := hL i hi
  exact ⟨G, hG, w795580.trans h, hD⟩

theorem w436748 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (w381272 j c i).vars ⊆ {i, j} := by
  unfold w381272
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : w028937) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem w038290 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (w028712 j c i).vars ⊆ {i, j} := by
  unfold w028712
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : w028937).vars ⊆ (X i : w028937).vars ∪ (C (c i : ℤ) * X j : w028937).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : w028937) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem w662140 (f : Fin 10 → w028937) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : w028937) (hP : P.vars ⊆ w515026 z) :
    (bind₁ f P).vars ⊆ w515026 z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [w515026, hj]

theorem w874499 (lam : Fin 10 → w028937) (μ T' c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937) :
    (w371478 lam μ T' c N w728383 α β').coeff 0 =
      C (((T' + μ).factorial ^ w728383.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * w728383.leadingCoeff) := by
  unfold w371478
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range w728383.natDegree,
      (Polynomial.C (w728383.coeff (w728383.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (w728383.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (w220509 μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem w821416 (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.w229605 K := by
  unfold Core.w229605
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem w138850 (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem w804211 (I H d w943703 : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (w143865 : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < w943703) : I ≤ H / d / w943703 + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr w143865
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := w983903 E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have w911673 : 0 ≤ H / d / w943703 := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end w733392.X.w485961

namespace w733392.X

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E Height

attribute [local irreducible] w733392.Core.w229605

theorem w530966 (w706616 : w867256) (w567992 : w284202) (w500506 : w885529) (w745300 : w481180) (w741182 : w708062) (w356625 : w581521)
    (w872827 : w094056) (w492877 : w562607) (w088322 : w733392.M.w102489) (w627551 : w733392.M.w882884) (w685679 : w733392.M.w030224)
    (hX1 : w778853) (hX2 : w468464) (w555566 : w441309) (w224574 : w000689) (w009529 : w575491) (w187420 : w900958) : w544509 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m w750954 w790760 hS w319278 hlm hm
  classical
  have w089670 := w733392.E.w520021
  have w588520 := w733392.X.w075603
  have hδ : 1024 ≤ δ := hK.trans w750954
  have hK1 : 1 ≤ K := by omega
  have w406952 : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.w229605 K := fun e he =>
    w485961.w821416 K δ e hK1 w790760 he
  have w462571 : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have w839788 : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => w485961.w138850 δ a (by omega)
  have w372449 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have w541066 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have w152520 : 0 ≤ Height.logHeight (Core.w291968 y q) := logHeight_nonneg _
  have w080462 : ∀ i, ξ i = aeval (w178212 y q) (mu i) := w485961.w310122 hS.2.1 ξ (w178212 y q) hS.2.2.1
  have w210198 : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [w080462 i]
    exact w485961.w553654 w _ (w485961.w610091 w y q hy' hq') _
  have w100801 : aeval ξ (bind₁ lam w085355) = q 0 - y 0 := by
    rw [w485961.w861565 ξ (w178212 y q) lam hS.2.2.1, w485961.w854021]
  obtain ⟨w871030, _, _, η, hη⟩ := w706616 F (w178212 y q) z δ ξ lam mu m hδ hS
  obtain ⟨w204581, w929990, w923604, w797225, w936918, -⟩ := w745300 F y q hy hq ht z δ ξ lam mu m hδ hS w319278 w871030 η hη
  have w637352 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ w871030 w871030, w101243 z η d i :=
    w500506 F w871030 z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ w871030 w871030 := fun i =>
    if h : i.val < z then (w637352 i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → w101243 z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (w637352 i h).exists.choose_spec
  by_cases w869464 : ∀ i : Fin 10, i.val < z → d i (w140923 lam η 0) = 0
  · left
    have h := w741182 F y q z δ ξ lam mu m w871030 η d hδ hS hη hd w869464
    have hΘ : v821188 δ ≤ Core.w229605 K := by
      unfold v821188
      exact w406952 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at w869464
  obtain ⟨i0, w802658, w863609⟩ := w869464
  have w563695 : z ≤ 10 := hS.1
  have w922698 : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, w595136, w936500, w291209, w543778⟩ := w872827 F y q ht z δ ξ lam mu m hδ hS w871030 η hη
  have w741564 : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← w100801, w485961.w064801]
    apply w485961.transfer hη
    rw [← w485961.w064801, ← w485961.w670867]
    exact w543778

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with w417681
    have w143865 : n0 ≠ 0 := by
      intro h
      apply w595136
      rw [hC, h, map_zero]
    have hI := w588520 F S ξ (q 0 - y 0) N n0 w143865 hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨w210198 w' hy' hq', ht', ?_⟩
      rw [w741564]
      simp only [Core.w034681, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (w291209 0).2.2
      rw [hC, w688363.w249352] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact w485961.w804211 _ _ _ _ n0 (δ ^ 312) (Core.w229605 K) hI hn (w406952 312 (by norm_num)) w143865
      w152520 w372449 w541066

  have w697155 : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, w271662, -, w230364, w178243⟩ := w492877 F z δ ξ m w871030 η hη w hw (w140923 lam η 0) d hd
    ⟨i0, w802658, w863609⟩ (N.coeff 0) (w291209 0).1 w697155
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (w271662 i).trans (by have := (w291209 0).2.1; omega)
  let w403721 := w948530 w c1 ξ
  let w455129 := w663739 w c1 lam
  let w178218 := w525347 w c1 mu
  let m1 := w663739 w c1 m
  let w305028 : Fin 10 → w871030 := fun i => aeval η (w028712 w c1 i)
  have hS1 : w960950 (w178212 y q) z δ w403721 w455129 w178218 m1 :=
    (w356625 F (w178212 y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have w239942 : ∀ i, aeval w403721 (w455129 i) = w178212 y q i := hS1.2.2.1
  have w387727 : w802876 z δ w403721 m1 w305028 := w567992 F w871030 z δ ξ m η w c1 hwz hη
  have w039659 : ∀ P : w028937, aeval w305028 (bind₁ (w381272 w c1) P) = aeval η P := fun P =>
    w485961.w827711 w089670 η w c1 P
  have w125231 : ∀ P : w028937, aeval w403721 (bind₁ (w381272 w c1) P) = aeval ξ P := fun P =>
    w485961.w827711 w089670 ξ w c1 P
  have hy1 : w140923 w455129 w305028 = w140923 lam η := funext fun i => w039659 _
  have w094685 : w656543 w455129 w305028 = w656543 lam η := funext fun i => w039659 _
  have w038255 : w312948 w455129 w305028 = w312948 lam η := by simp only [w312948, hy1, w094685]
  have w133814 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ w871030 w871030, w101243 z w305028 d i :=
    w500506 F w871030 z δ w403721 m1 w305028 w387727
  let d1 : Fin 10 → Derivation ℚ w871030 w871030 := fun i =>
    if h : i.val < z then (w133814 i h).exists.choose else 0
  have w110546 : ∀ i : Fin 10, i.val < z → w101243 z w305028 (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (w133814 i h).exists.choose_spec
  have w319319 : d1 w (w140923 w455129 w305028 0) ≠ 0 := by
    rw [hy1]
    exact w178243 (d1 w) (w110546 w hwz)
  by_cases w264725 : ∀ i : Fin 10, i.val < z → w733392.M.w224396 (d1 i) (w140923 w455129 w305028) 0
  · right; left
    exact w485961.w892630 y _ _ (w406952 14 (by norm_num))
      (w627551 F y q hy hq ht z δ w403721 w455129 w178218 m1 hδ w922698 hS1 w871030 w305028 d1 w387727 (by rw [hy1]; exact w204581)
        w110546 w hw w319319 w264725)
  push Not at w264725
  obtain ⟨w674330, hi1, w868103⟩ := w264725
  obtain ⟨n, hn, -⟩ := w088322 w871030 (d1 w674330) (w140923 w455129 w305028) (by rw [hy1]; exact w797225)
  obtain ⟨n', hn', -⟩ := w088322 w871030 (d1 w674330) (w656543 w455129 w305028) (by rw [w094685]; exact w936918)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact w868103 hn
  have w171886 := w685679 F y q hy hq ht z δ w403721 w455129 w178218 m1 hδ w922698 hS1 w871030 w305028 d1 w387727
    ⟨by rw [hy1]; exact w204581, by rw [w094685]; exact w929990⟩ w110546 w hw w319319 w674330 hi1 n n' hn hn' hnn
  let w593857 : w028937 →+* w028937 := (bind₁ (w381272 w c1)).toRingHom
  let N' := N.map w593857
  have w761541 : ∀ i, N'.coeff i = bind₁ (w381272 w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have w400209 := fun H => w089670 10 w c1 (δ ^ 14 + 1) hc1 H
  have w661739 : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [w761541, (w400209 _).1]
    exact (w291209 i).2.1
  have w399687 : ∀ i, w061632 (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [w761541]
    calc _ ≤ w061632 (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (w400209 _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (w291209 i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (w291209 i).2.1
  have w058333 : ∀ i, (N'.coeff i).vars ⊆ w515026 z := fun i => by
    rw [w761541]
    exact w485961.w662140 _ z w hwz (w485961.w436748 w c1) _ (w291209 i).1
  have w918684 : w813283 w (N'.coeff 0) := by
    rw [w761541]
    exact w230364
  have w694450 : N'.natDegree ≤ w957363 δ := Polynomial.natDegree_map_le.trans w936500
  have w054762 : (N'.map (ev w403721)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev w403721).comp w593857 = ev ξ := RingHom.ext fun P => w125231 P
    rw [this]
    exact w741564
  have w236541 : w312948 w455129 w305028 ≠ 0 := by
    rw [w038255]
    exact w923604
  obtain ⟨c, hc, w961853, w629236⟩ := hX1 F z δ w403721 w455129 m1 hδ w871030 w305028 w387727 w hw (N'.coeff 0) w918684
    (w661739 0) w236541 w171886
  obtain ⟨w728383, w403388, hPdeg, w175862, w942914, hcop⟩ := hX2 F y q z δ w403721 w455129 w178218 m1 hδ hS1 w871030 w305028 w387727
    w hw (N'.coeff 0) w918684 (w661739 0) c hc w236541 w961853 (fun nu π hp h0 => (w629236 nu π hp h0).2)
  have w061694 : w728383.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg w728383.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have w776288 : w061632 w728383.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => w061632 (w728383.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ w728383.natDegree)).trans w175862
  obtain ⟨α, β', w128750, w932615, w878976, w329127, w139507, w384610, w760273, w470264, w526626, w033122⟩ :=
    w555566 z δ w hw hδ (N'.coeff 0) w728383.leadingCoeff w918684 (w661739 0) (w399687 0) (w403388 _) w061694
      w776288 hcop
  have w739465 : w853463 w728383 w403721 ((q 0 - y 0) ^ w543874 δ) (aeval (w178212 y q) (w543063 (w543874 δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ w543874 δ = aeval w403721 ((bind₁ w455129 w085355) ^ w543874 δ) := by
      rw [map_pow, w485961.w861565 w403721 _ w455129 w239942, w485961.w854021]
    have e2 : aeval (w178212 y q) (w543063 (w543874 δ) c) = aeval w403721 (bind₁ w455129 (w543063 (w543874 δ) c)) :=
      (w485961.w861565 w403721 _ w455129 w239942 _).symm
    rw [e1, e2, w485961.w442375]
    apply w485961.transfer w387727
    rw [← w485961.w442375, map_pow, ← w485961.w670867]
    exact w942914

  have w270963 : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (w403721 i) ≤ 1 := by
    intro w' hy' hq' i
    exact w485961.w553654 w' ξ (w210198 w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.w229605 K, Core.v621234 w' y q T) → ∀ T', 1 ≤ T' →
      T' + w543874 δ ≤ Core.w229605 K → ∀ w' ∈ S,
      Core.w034681 w' (((w371478 w455129 (w543874 δ) T' c N' w728383 α β').map (ev w403721)).eval (q 0 - y 0)) ≤
        Core.w034681 w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' w171548 w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact w009529 F w' y q w403721 w455129 w239942 (w270963 w' hy' hq') (w543874 δ) T' c N' w728383 α β' ht w054762 w739465
      (w224574 F w' y q (w543874 δ) T' c hT' ht (hSt w' hw' _ w171548))
  have w370251 : 1 + w543874 δ ≤ δ ^ 29 := by
    unfold w543874
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := w839788 28
    omega
  have w241349 : w728383.natDegree ≤ δ ^ 43 := by
    have := hPdeg w728383.natDegree le_rfl
    omega
  by_cases w101832 : (α * N'.coeff 0 + β' * w728383.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp w101832
    set nb : ℤ := (α * N'.coeff 0 + β' * w728383.leadingCoeff).coeff 0 with w000920
    have hnb : nb ≠ 0 := by
      intro h
      apply w878976
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + w543874 δ).factorial ^ w728383.natDegree : ℕ) : ℤ) * nb with w417681
    have w143865 : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have w639332 : (w371478 w455129 (w543874 δ) 1 c N' w728383 α β').coeff 0 = C n0 := by
      rw [w485961.w874499, hC, w417681, map_mul]
    have w857782 : 1 + w543874 δ ≤ Core.w229605 K := w370251.trans (w406952 29 (by norm_num))
    have hI := w588520 F S w403721 (q 0 - y 0) (w371478 w455129 (w543874 δ) 1 c N' w728383 α β') n0 w143865 w639332
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨w270963 w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl w857782 w' hw'
        rwa [pow_one] at h)
    have w789831 : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := w033122
      rw [hC, w688363.w249352] at h
      exact h
    have w618006 : (1 + w543874 δ).factorial ≤ 2 ^ ((1 + w543874 δ) * (1 + w543874 δ)) := by
      calc (1 + w543874 δ).factorial ≤ (1 + w543874 δ) ^ (1 + w543874 δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + w543874 δ)) ^ (1 + w543874 δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + w543874 δ) * (1 + w543874 δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + w543874 δ) * (1 + w543874 δ) * w728383.natDegree + δ ^ 1530 ≤ Core.w229605 K := by
      have h1 : (1 + w543874 δ) * (1 + w543874 δ) * w728383.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul w370251 w370251) w241349
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact w462571 _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := w839788 1530
      exact le_trans (by omega) (w406952 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + w543874 δ) * (1 + w543874 δ) * w728383.natDegree + δ ^ 1530) := by
      rw [w417681, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left w618006 _) w789831
    rw [← Finset.sum_div] at hI ⊢
    exact w485961.w804211 _ _ _ _ n0 _ (Core.w229605 K) hI hn hE w143865 w152520 w372449 w541066
  have w126938 : 0 < (α * N'.coeff 0 + β' * w728383.leadingCoeff).totalDegree := Nat.pos_of_ne_zero w101832
  obtain ⟨T', w109557, hD0, hT', w366318, w409063, w241688, w269994, w596576, w660189, w928660⟩ :=
    w187420 F y q z δ K w403721 w455129 w178218 m1 hK w750954 hS1 w hw c1 hc1 c N' w728383 α β' hc w918684 w694450
      (fun i => ⟨w058333 i, w661739 i, w399687 i⟩) w403388 hPdeg w175862 w128750 w932615 w139507 w384610 w470264 w526626
      w329127 w126938 w760273 w054762
  right; right
  intro S hSt
  have w843253 : (bind₁ (w028712 w c1) w409063).totalDegree ≤ w109557 := by
    rw [(w400209 w409063).2.1]
    exact w596576
  have w764026 : bind₁ (w028712 w c1) w409063 ≠ 0 := by
    intro h
    apply w241688
    rw [← w485961.w196438 w089670 w c1 w409063, h, map_zero]
  have w635318 : (bind₁ (w028712 w c1) w409063).vars ⊆ w515026 z :=
    w485961.w662140 _ z w hwz (w485961.w038290 w c1) _ w269994
  have w107972 : aeval ξ (bind₁ (w028712 w c1) w409063) = aeval w403721 w409063 := w485961.w588258 ξ w c1 w409063
  have w713276 : aeval ξ (bind₁ (w028712 w c1) w409063) ≠ 0 := w319278 _ w764026 w635318 w660189
  have w902941 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have w171548 : T' + w543874 δ ≤ Core.w229605 K := by
    have h1 : w543874 δ ≤ δ ^ 673 := by
      unfold w543874
      exact w462571 _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := w839788 673
    exact le_trans (by omega) (w406952 674 (by norm_num))
  have w045178 : ∀ w' ∈ S, Core.w034681 w' (aeval ξ (bind₁ (w028712 w c1) w409063)) ≤
      Core.w034681 w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [w107972]
    exact w928660 w' (w270963 w' hy' hq') (hR S hSt T' w902941 w171548 w' hw')
  have h5 := w659411 F y q ξ δ lam mu hS.2.1 hS.2.2.1 K w109557 T' _ S hK1 w750954 hD0 hT' w843253 w660189
    w713276 w045178
  have w155282 : 2 * v821188 δ ≤ Core.w229605 K := by
    unfold v821188
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := w839788 20000
    exact h.trans (w406952 20001 (by norm_num))
  have w622136 : 2 * (v821188 δ : ℝ) ≤ (Core.w229605 K : ℝ) := by exact_mod_cast w155282
  linarith


theorem w135523 (w685679 : w733392.M.w030224) (hX2 : w468464) (w187420 : w900958) : w544509 :=
  w530966 w733392.E.w568204 w733392.E.w785855 w733392.E.w795880 w733392.E.w805891 w733392.E.w721961
    w733392.X.w504891 w733392.X.w108407 w733392.X.w790598 w733392.M.w461500 w733392.M.w309309 w685679
    w733392.X.w205506 hX2 w733392.X.w173037 w733392.X.w037456 w733392.X.w764548 w187420

end w733392.X
