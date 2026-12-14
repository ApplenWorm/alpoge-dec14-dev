import P.M84950
import P.M36810

section

noncomputable section
namespace w403962.w179356.v298554.w596160
open w439130 w439130.V w439130.V.w704960 NumberField Matrix

theorem w779032 (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log ((padicNorm (q : ℕ) x : ℚ) : ℝ) =
        -(padicValRat (q : ℕ) x : ℝ) * Real.log ((q : ℕ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  push_cast
  ring

theorem w351001 (q : Nat.Primes) : 0 < Real.log ((q : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast q.2.one_lt)

theorem w074975 (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    (0 : ℝ) < ((padicNorm (q : ℕ) x : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero hx]
  push_cast
  exact zpow_pos (by exact_mod_cast q.2.pos) _

theorem w404500 (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) = 1 ↔ padicValRat (q : ℕ) x = 0 := by
  constructor
  · intro h
    have h1 := w779032 q hx
    rw [h, Real.log_one] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact_mod_cast neg_eq_zero.mp h2
    · exact absurd h2 (w351001 q).ne'
  · intro h
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [padicNorm.eq_zpow_of_nonzero hx, h]
    simp

theorem w542740 (q : Nat.Primes) {x : ℚ} (hx : 0 ≤ padicValRat (q : ℕ) x) :
    padicNorm (q : ℕ) x ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rw [padicNorm.eq_zpow_of_nonzero h0]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (neg_nonpos.mpr hx)

theorem w940801 (q : Nat.Primes) {c : ℚ}
    (h : 0 ≤ padicValRat (q : ℕ) ((q : ℕ) * c)) :
    padicNorm (q : ℕ) c ≤ (q : ℕ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 := w542740 q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1

theorem w943065 (x : ℚ) : {q : Nat.Primes | padicValRat (q : ℕ) x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Set.finite_empty.subset fun q hq => hq (by simp)
  refine ((x.num.natAbs * x.den).primeFactors.finite_toSet.preimage
      Subtype.val_injective.injOn).subset ?_
  intro q hq
  refine Nat.mem_primeFactors.mpr ⟨q.2, ?_,
      mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) x.den_nz⟩
  by_contra hd
  apply hq
  have h1 : ¬ (q : ℕ) ∣ x.num.natAbs := fun h => hd (dvd_mul_of_dvd_left h _)
  have h2 : ¬ (q : ℕ) ∣ x.den := fun h => hd (dvd_mul_of_dvd_right h _)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd h1,
      padicValNat.eq_zero_of_not_dvd h2]

theorem w355891 (s : ℕ) : Real.log (s.factorial : ℝ) ≤ (s : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have h1 : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast Nat.factorial_le_pow s
  have hpos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc Real.log s.factorial ≤ Real.log ((s : ℝ) ^ s) := Real.log_le_log hpos h1
    _ = s * Real.log s := Real.log_pow _ _
    _ ≤ s * (s - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs') hs'.le
    _ ≤ (s : ℝ) ^ 2 := by nlinarith

theorem w698411 {s : ℕ} (N : Matrix (Fin s) (Fin s) ℚ) (h : ∀ a k, |N a k| ≤ 1) :
    |N.det| ≤ s.factorial := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (x := (1 : ℚ)) fun a k => by simpa using h a k
  simpa using this

theorem w853682 {s : ℕ} {Φ : Type} (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ)
    (I : Fin s → Φ) :
    C.det * v015178 (fun i a => V a i / f i) I =
        (Matrix.of fun a k => (C * V) a (I k) / f (I k)).det := by
  rw [v015178, ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

theorem w982989 (g : InfinitePlace ℚ → ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v (g v)) =
        Real.log |((g default : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  have h : (default : InfinitePlace ℚ).mult = 1 := by
    rw [InfinitePlace.mult, ite_eq_left]
    rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace]
    exact Rat.isReal_infinitePlace
  rw [h, Rat.infinitePlace_apply]
  simp

theorem w591663 (e : FinitePlace ℚ ≃ Nat.Primes) (F : FinitePlace ℚ → ℝ) (o : Nat.Primes → ℝ)
    (S : Finset Nat.Primes) (h : ∀ q, F (e.symm q) = o q * Real.log ((q : ℕ) : ℝ))
    (hS : ∀ q ∉ S, o q = 0) :
    ∑ᶠ w, F w = ∑ q ∈ S, o q * Real.log ((q : ℕ) : ℝ) := by
  rw [← finsum_comp_equiv e.symm]
  simp only [h]
  apply finsum_eq_sum_of_support_subset
  intro q hq
  by_contra w569101
  exact hq (by simp [hS q w569101])

theorem w383491 {s : ℕ} {Φ : Type} (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ) (I : Fin s → Φ) (q : Nat.Primes) (w : FinitePlace ℚ)
    (hw : ∀ x, w x = ((padicNorm (q : ℕ) x : ℚ) : ℝ)) (hf : ∀ i, f i ≠ 0)
    (hC : ∀ a, w820376.w552837.w868657 (q : ℕ) f ((C * V) a)) :
    w (C.det * v015178 (fun i a => V a i / f i) I) ≤ if ∃ k,
        w (f (I k)) ≠ 1 then ((q : ℕ) : ℝ) else 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hw' : ∀ x, w.1 x = ((padicNorm (q : ℕ) x : ℚ) : ℝ) := hw
  choose c w173639 hc using hC
  have hna : IsNonarchimedean w.1 := fun x y => by
    rw [hw', hw', hw']
    have h := padicNorm.nonarchimedean (p := (q : ℕ)) (q := x) (r := y)
    calc ((padicNorm (q : ℕ) (x + y) : ℚ) : ℝ) ≤
          ((max (padicNorm (q : ℕ) x) (padicNorm (q : ℕ) y) : ℚ) : ℝ) := by
          exact_mod_cast h
      _ = _ := Rat.cast_max _ _
  let g : Fin s → ℚ := fun k => (padicValRat (q : ℕ) (f (I k)) : ℚ)
  let A : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (C * V) a (I k) / f (I k) - c a * g k
  have hsplit : (Matrix.of fun a k => (C * V) a (I k) / f (I k)) = A + vecMulVec c g := by
    ext a k
    simp [A, vecMulVec_apply]
  have hA : ∀ a k, w.1 (A a k) ≤ 1 := fun a k => by
    rw [hw']
    exact_mod_cast w542740 q (hc a (I k))
  have hcb : ∀ a, w.1 (c a) ≤ ((q : ℕ) : ℝ) := fun a => by
    rw [hw']
    exact_mod_cast w940801 q (w173639 a)
  have hgb : ∀ k, w.1 (g k) ≤ 1 := fun k => by
    rw [hw']
    exact_mod_cast padicNorm.of_int (p := (q : ℕ)) (padicValRat (q : ℕ) (f (I k)))
  rw [w853682, hsplit]
  by_cases hε : ∃ k, w (f (I k)) ≠ 1
  · rw [ite_eq_left hε]
    refine w322274.v879065.w995768 ℚ w.1 s A c g _ hna
        (by exact_mod_cast q.2.one_lt.le) hA fun a k => ?_
    rw [map_mul]
    calc w.1 (c a) * w.1 (g k) ≤ ((q : ℕ) : ℝ) * 1 :=
          mul_le_mul (hcb a) (hgb k) (w.1.nonneg _) (by positivity)
      _ = _ := mul_one _
  · rw [ite_eq_right hε]
    have hg0 : ∀ k, g k = 0 := fun k => by
      have h1 : w (f (I k)) = 1 := by
        by_contra h2
        exact hε ⟨k, h2⟩
      rw [hw] at h1
      simp [g, (w404500 q (hf _)).mp h1]
    refine w322274.v879065.w995768 ℚ w.1 s A c g 1 hna le_rfl hA fun a k => ?_
    simp [hg0]

end w403962.w179356.v298554.w596160

namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 NumberField Matrix w179356.v298554.w596160

theorem w842784 : w596160 := by
  rintro ⟨e, he⟩ s Φ _ f V W hf hW
  classical
  simp only [w289413, not_forall, not_le, exists_prop] at hW
  obtain ⟨aI, w452174, ha, hb, hsum⟩ := hW
  have w107972 : ∀ (q : Nat.Primes) (x : ℚ), (e.symm q) x = ((padicNorm (q : ℕ) x : ℚ) : ℝ) :=
      fun q x => by
    rw [(he _).2, Equiv.apply_symm_apply]
    rfl
  have hnorm : ∀ q : Nat.Primes,
      ((Ideal.absNorm (e.symm q).maximalIdeal.asIdeal : ℕ) : ℝ) = ((q : ℕ) : ℝ) := fun q => by
    rw [(he _).1, Equiv.apply_symm_apply]
  set μ : Φ → Fin s → ℚ := fun i a => V a i / f i
  let o : Nat.Primes → ℝ := fun q => -(padicValRat (q : ℕ) (v015178 μ (w452174 (e.symm q))) : ℝ) -
    if ∃ k, (e.symm q) (f (w452174 (e.symm q) k)) ≠ 1 then 1 else 0
  have hfin : (Function.support o).Finite := by
    refine ((Set.finite_iUnion fun I : Fin s → Φ => w943065 (v015178 μ I)).union
      (Set.finite_iUnion fun φ : Φ => w943065 (f φ))).subset ?_
    intro q hq
    rw [Function.mem_support] at hq
    by_cases h1 : padicValRat (q : ℕ) (v015178 μ (w452174 (e.symm q))) = 0
    · right
      have hε : ∃ k, (e.symm q) (f (w452174 (e.symm q) k)) ≠ 1 := by
        by_contra hn
        exact hq (by simp only [o, h1, ite_eq_right hn]; simp)
      obtain ⟨k, hk⟩ := hε
      refine Set.mem_iUnion.mpr ⟨w452174 (e.symm q) k, ?_⟩
      intro h0
      exact hk ((w107972 q _).trans ((w404500 q (hf _)).mpr h0))
    · left
      exact Set.mem_iUnion.mpr ⟨w452174 (e.symm q), h1⟩
  set S := hfin.toFinset with hS
  have hSo : ∀ q ∉ S, o q = 0 := fun q hq => by
    rw [hS, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    exact hq
  simp only [w439130.V.w449595] at hsum
  rw [w982989, w591663 e _ o S ?w220495 hSo] at hsum
  case w220495 =>
    intro q
    rw [w107972 q (v015178 μ _), w779032 q (hb _), hnorm q]
    simp only [o]
    split_ifs <;> ring
  refine ⟨S, o, Real.log |((v015178 μ (aI default) : ℚ) : ℝ)| - Real.log s.factorial, hSo, ?_,
    fun C w557112 => ⟨fun q hL => ?_, fun w821773 => ?_⟩⟩
  · have := w355891 s
    linarith
  · have h := w383491 f V C (w452174 (e.symm q)) q (e.symm q) (w107972 q) hf hL
    have hdm : C.det * v015178 μ (w452174 (e.symm q)) ≠ 0 := mul_ne_zero w557112 (hb _)
    rw [w107972 q (C.det * _)] at h
    have hl := w596160.w351001 q
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have w573381 := padicValRat.mul (p := (q : ℕ)) w557112 (hb (e.symm q))
    simp only [o]
    split_ifs at h ⊢ with hε
    · have h1 := Real.log_le_log (w074975 q hdm) h
      rw [w779032 q hdm, w573381] at h1
      push_cast at h1
      have h2 : (-((padicValRat (q : ℕ) C.det : ℝ) +
          (padicValRat (q : ℕ) (v015178 μ (w452174 (e.symm q))) : ℝ))) *
          Real.log ((q : ℕ) : ℝ) ≤ 1 * Real.log ((q : ℕ) : ℝ) := by linarith
      have := le_of_mul_le_mul_right h2 hl
      linarith
    · have h1 := Real.log_le_log (w074975 q hdm) h
      rw [w779032 q hdm, w573381, Real.log_one] at h1
      push_cast at h1
      have h2 : (-((padicValRat (q : ℕ) C.det : ℝ) +
          (padicValRat (q : ℕ) (v015178 μ (w452174 (e.symm q))) : ℝ))) *
          Real.log ((q : ℕ) : ℝ) ≤ 0 * Real.log ((q : ℕ) : ℝ) := by linarith
      have := le_of_mul_le_mul_right h2 hl
      linarith
  · have h := w698411 (Matrix.of fun a k =>
        (C * V) a (aI default k) / f (aI default k))
      fun x k => by simpa using w821773 x (aI default k)
    rw [← w853682] at h
    have hh : |(C.det : ℝ)| * |((v015178 μ (aI default) : ℚ) : ℝ)| ≤ (s.factorial : ℝ) := by
      rw [← abs_mul]
      exact_mod_cast h
    have hp1 : 0 < |(C.det : ℝ)| := abs_pos.mpr (by exact_mod_cast w557112)
    have hp2 : 0 < |((v015178 μ (aI default) : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast ha default)
    have := Real.log_le_log (mul_pos hp1 hp2) hh
    rw [Real.log_mul hp1.ne' hp2.ne'] at this
    linarith

end w403962.w179356.v298554
