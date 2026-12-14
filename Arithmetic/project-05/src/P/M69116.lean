import P.M70888
import P.M84713

open w403962.v724242
namespace w595962.w325710

open Finset Polynomial

section
variable {F : Type} [NormedField F]

theorem w577650 {α : Type} {P : F[X]} {t : Finset α} {c : α → F} (h₁ : ∀ a ∈ t, ∃ k,
    P.coeff k = c a)
    (h₂ : ∀ k, P.coeff k ≠ 0 → ∃ a ∈ t, P.coeff k = c a) :
    P.gaussNorm (NormedField.toAbsoluteValue F) 1 = (t.sup fun a => ‖c a‖₊ : NNReal) := by
  obtain ⟨k, e⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue F) 1
  have le := P.le_gaussNorm (NormedField.toAbsoluteValue F) zero_le_one
  simp only [e, one_pow, mul_one] at le ⊢
  refine congrArg NNReal.toReal (le_antisymm (a := ‖P.coeff k‖₊) ?_ (Finset.sup_le fun a m => ?_))
  · by_cases o : P.coeff k = 0
    · simp [o]
    · obtain ⟨a, m, q⟩ := h₂ k o
      exact q ▸ Finset.le_sup (f := fun a => ‖c a‖₊) m
  · obtain ⟨l, q⟩ := h₁ a m
    exact q ▸ le l

variable [IsUltrametricDist F]

theorem w478820 {ρ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype ι] {w : ι →
    ℕ} (hw : Function.Injective w)
    (c : ρ → ι → F) {N : ℕ} (hN : ∀ i, w i ≤ N) :
    ((range (Fintype.card ρ * N + 1)).sup fun k => ‖∑ j : ρ → ι with ∑ r, w (j r) = k, ∏ r,
      c r (j r)‖₊) =
      ∏ r, univ.sup fun i => ‖c r i‖₊ := by
  classical
  have := gaussNorm_isAbsoluteValue (v := NormedField.toAbsoluteValue F)
    IsUltrametricDist.isNonarchimedean_norm one_pos
  have one (r i) : (∑ i, C (c r i) * X ^ w i).coeff (w i) = c r i := by simp [hw.eq_iff]
  have all (k) : (∏ r, ∑ i, C (c r i) * X ^ w i).coeff k = ∑ j : ρ → ι with ∑ r, w (j r) = k, ∏ r,
    c r (j r) := by
    simp only [Fintype.prod_sum, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, finsetSum_coeff,
      coeff_C_mul_X_pow, sum_filter, eq_comm]
  rw [← NNReal.coe_inj, NNReal.coe_prod, ← w577650 (fun k _ => ⟨k, all k⟩) fun k o =>
    ⟨k, ?_, all k⟩,
    IsAbsoluteValue.map_prod (gaussNorm _ 1)]
  · refine prod_congr rfl fun r _ => w577650 (fun i _ => ⟨_, one r i⟩) fun k o => ?_
    obtain ⟨i, m, q⟩ := exists_ne_zero_of_sum_ne_zero ((finsetSum_coeff _ _ k).symm.trans_ne o)
    obtain rfl : k = w i := by_contra fun e => q (by simp [e])
    exact ⟨i, m, one r i⟩
  · obtain ⟨j, m, -⟩ := exists_ne_zero_of_sum_ne_zero (all k ▸ o)
    exact mem_range_succ_iff.2 ((mem_filter.1 m).2 ▸ sum_le_card_nsmul _ _ N fun r _ => hN _)

theorem w352874 (I : Finset ℕ) (A : ℕ → ℤ) :
    ‖((I.gcd A : ℤ) : F)‖₊ = I.sup fun l => ‖(A l : F)‖₊ := by
  have mul (a b : ℤ) : ‖((a * b : ℤ) : F)‖₊ ≤ ‖(a : F)‖₊ := by
    rw [Int.cast_mul, nnnorm_mul]
    exact mul_le_of_le_one_right' (IsUltrametricDist.nnnorm_intCast_le_one F b)
  refine le_antisymm ?_ (Finset.sup_le fun l m => ?_)
  · obtain ⟨g, e⟩ := I.gcd_eq_sum_mul A
    rw [e, Int.cast_sum]
    exact (nnnorm_sum_le_sup_nnnorm _ _).trans (Finset.sup_mono_fun fun l _ => mul _ _)
  · obtain ⟨c, e⟩ := Finset.gcd_dvd (f := A) m
    exact (congrArg (fun a : ℤ => ‖(a : F)‖₊) e).trans_le (mul _ _)

end

theorem w340573 {g m : ℤ} :
    g ∣ m ↔ ∀ (p : ℕ) [Fact p.Prime], ‖(m : PadicAlgCl p)‖₊ ≤ ‖(g : PadicAlgCl p)‖₊ := by
  refine ⟨fun ⟨c, e⟩ p _ => ?_, fun h => Int.natAbs_dvd_natAbs.1
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp d => ?_)⟩
  · rw [e, Int.cast_mul, nnnorm_mul]
    exact mul_le_of_le_one_right' (IsUltrametricDist.nnnorm_intCast_le_one _ c)
  · have := Fact.mk hp
    have e (a : ℤ) : p ^ k ∣ a.natAbs ↔ ‖(a : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
      rw [← Int.natCast_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd,
        ← norm_algebraMap' (PadicAlgCl p),
        map_intCast]
    exact (e m).2 (le_trans (h p) ((e g).1 d))

theorem w486655 (I : Finset ℕ) (a a' : ℕ → ℚ) : (∀ k ∈ I,
    (I.gcd fun l => ((∏ k ∈ I, (a k).den * (a' k).den : ℚ) * a l).num) ∣
      ((∏ k ∈ I, (a k).den * (a' k).den : ℚ) * a' k).num) ↔ ∀ (p : ℕ) [Fact p.Prime],
        (I.sup fun k => ‖(a' k : PadicAlgCl p)‖₊) ≤ I.sup fun k => ‖(a k : PadicAlgCl p)‖₊ := by
  simp only [← Nat.cast_mul, ← Nat.cast_prod]
  have d (k) (m : k ∈ I) := dvd_prod_of_mem (fun k => (a k).den * (a' k).den) m
  have Q₀ : ∏ k ∈ I, (a k).den * (a' k).den ≠ 0 := by positivity
  generalize ∏ k ∈ I, (a k).den * (a' k).den = Q at d Q₀
  have e (p : ℕ) [Fact p.Prime] {b : ℕ → ℚ} (o : ∀ k ∈ I, (b k).den ∣ Q) :
      (I.sup fun k => ‖((Q * b k).num : PadicAlgCl p)‖₊) =
        ‖(Q : PadicAlgCl p)‖₊ * I.sup fun k => ‖(b k : PadicAlgCl p)‖₊ := by
    rw [NNReal.mul_finset_sup]
    refine sup_congr rfl fun k m => ?_
    obtain ⟨c, rfl⟩ := o k m
    rw [← nnnorm_mul, ← Rat.cast_natCast (α := PadicAlgCl p), ← Rat.cast_mul, Nat.cast_mul,
      mul_right_comm,
      Rat.den_mul_eq_num, ← Int.cast_natCast c, ← Int.cast_mul, Rat.num_intCast, Rat.cast_intCast]
  simp only [w340573, w352874]
  refine .trans ⟨fun h p i k m => @h k m p i, fun h k m p i => h p i k m⟩ (forall₂_congr fun p _ =>
    ?_)
  rw [← Finset.sup_le_iff, e p fun k m => dvd_of_mul_left_dvd (d k m), e p fun k m =>
    dvd_of_mul_right_dvd (d k m),
    mul_le_mul_iff_right₀ (nnnorm_pos.2 (Nat.cast_ne_zero.2 Q₀))]

variable {s : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (w507421 f)} {φ : w507421 f →+* w687479}

variable {ι : Type} [Fintype ι] {w : ι → ℕ} {z : ι → w507421 f} {u : w507421 f}

theorem w200862.w110120 (h : w200862 Z φ) (w : ι → ℕ) (z : ι → w507421 f) (k : ℕ) :
    (w158369 Z w z k : w687479) = ∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z,
      φ (v251235 r (z (j r))) := by
  have : IsGalois ℚ w687479 := {}
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ)
    (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, φ (v251235 r (z (j r))))).2 fun γ => by
      choose σ hσ using fun r : Z => (h.extend r r.2).2
      choose τ m hτ using fun r : Z => h.restrict (γ.toRingEquiv * σ r)
      have move (r : Z) (x) : γ (φ (v251235 r x)) = φ (v251235 (τ r) x) :=
        (congrArg γ (hσ r x)).symm.trans (hτ r x)
      let π := Equiv.ofBijective (fun r : Z =>
        (⟨τ r, m r⟩ : Z)) (Finite.injective_iff_bijective.1 fun r r' o => by
        refine Subtype.ext (h.injective (γ.injective ?_))
        rw [← (h.extend r r.2).1, ← (h.extend r' r'.2).1, move, move,
          show τ r = τ r' from congrArg Subtype.val o])
      simp only [map_sum, map_prod, move]
      exact sum_equiv (π.arrowCongr (.refl ι)) (fun j => by
        simp only [mem_filter, mem_univ, true_and, ← π.symm.sum_comp fun r => w (j r)]
        rfl) fun j _ => Fintype.prod_equiv π _ _ fun r => by simp [π]
  have : (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, v251235 r (z (j r))) = algebraMap ℚ
    (w507421 f) q :=
    h.injective (by simp only [map_sum, map_prod, ← e, RingHom.map_rat_algebraMap])
  rw [w158369, this, ← e]
  exact congrArg Rat.cast (Matrix.algebraMap_matrix_apply.trans (ite_eq_left rfl))

theorem w200862.w388814 (h : w200862 Z φ) (hw : Function.Injective w) (z : ι →
    w507421 f) {N p : ℕ}
    (hN : ∀ i, w i ≤ N) [Fact p.Prime] (e : w687479 →+* PadicAlgCl p) :
    ((range (#Z * N + 1)).sup fun k => ‖(w158369 Z w z k : PadicAlgCl p)‖₊) =
      ∏ r : Z, univ.sup fun i => ‖e (φ (v251235 r (z i)))‖₊ := by
  simp only [← w478820 hw _ hN, Fintype.card_coe, ← map_ratCast e, h.w110120, map_sum,
    map_prod]

theorem w393198 {ρ : Type} [Fintype ρ] {c : ρ → Option ι → NNReal} {i : ι} (h : ∀ r,
    c r i ≠ 0) :
    ∏ r, univ.sup (c r) ≤ ∏ r, univ.sup (fun i : ι => c r i) ↔ ∀ r, ∃ j : ι, c r j ≠ 0 ∧
      c r none ≤ c r j := by
  have le (r) (j : ι) : c r j ≤ univ.sup fun i : ι => c r i :=
    Finset.le_sup (f := fun i : ι => c r i) (mem_univ j)
  refine ⟨fun k r => ?_, fun k => prod_le_prod fun r _ => Finset.sup_le ?_⟩
  · obtain ⟨j, -, q⟩ := exists_mem_eq_sup univ ⟨i, mem_univ i⟩ fun i : ι => c r i
    exact ⟨j, ((h r).bot_lt.trans_le ((le r i).trans_eq q)).ne', not_lt.1 fun lt =>
      k.not_gt (prod_lt_prod₀
      (fun r _ => (h r).bot_lt.trans_le (le r i)) (fun r _ => Finset.sup_le fun j _ =>
        Finset.le_sup (mem_univ _))
        ⟨r, mem_univ r, q.trans_lt (lt.trans_le (Finset.le_sup (mem_univ _)))⟩)⟩
  · rintro (_ | j) -
    exacts [(k r).elim fun j o => o.2.trans (le r j), le r j]

theorem w200862.w528871 (h : w200862 Z φ) (hw : Function.Injective w) :
    w098372 Z w z u ↔ w500549 1 (φ u) (Set.range fun i => φ (z i)) := by
  have := AlgebraicClosure.isAlgebraic ℚ
  have place (p : ℕ) [Fact p.Prime] : w687479 →+* PadicAlgCl p :=
    (IsAlgClosed.lift : w687479 →ₐ[ℚ] PadicAlgCl p)
  have hw' : Function.Injective fun o : Option ι => o.elim 0 (w · + 1) := by
    rintro (_ | i) (_ | j) <;> simp [hw.eq_iff]
  have le (i) : w i ≤ univ.sup w := Finset.le_sup (mem_univ i)
  choose γ hγ using fun r : Z => (h.extend r r.2).2
  have key {i} (z₀ : z i ≠ 0) (p : ℕ) [Fact p.Prime] (e : w687479 →+* PadicAlgCl p) :=
    (congrArg₂ LE.le (h.w388814 hw'
    (fun o => o.elim u z) (N := univ.sup w + 1) (by rintro (_ | i) <;> simp [le]) e)
      (h.w388814 hw z (fun i => Nat.le_succ_of_le (le i)) e)).to_iff.trans
        (w393198 (i := i)
        fun r => by simpa [← hγ, map_eq_zero_iff φ h.injective] using z₀)
  unfold w098372
  simp only [w486655]
  refine ⟨fun ⟨⟨i, z₀⟩, k⟩ p _ e _ => ?_, fun d => ?_⟩
  · obtain ⟨r, m, hr⟩ := h.restrict 1
    obtain ⟨j, o⟩ := (key z₀ p e).1 (k p) ⟨r, m⟩
    exact ⟨_, ⟨j, rfl⟩, by simpa [← hr, ← NNReal.coe_le_coe] using o⟩
  · obtain ⟨_, ⟨i, rfl⟩, z₀, -⟩ := d 2 (place 2) (by simp)
    replace z₀ : z i ≠ 0 := fun o => z₀ (by simp [o])
    refine ⟨⟨i, z₀⟩, fun p _ => (key z₀ p (place p)).2 fun r => ?_⟩
    obtain ⟨_, ⟨j, rfl⟩, o⟩ := d p ((place p).comp (γ r)) (by simp)
    exact ⟨j, by simpa [← hγ, ← NNReal.coe_le_coe] using o⟩

end w595962.w325710
