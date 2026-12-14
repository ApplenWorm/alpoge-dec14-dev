import P.M38759
import P.M21288
set_option autoImplicit false

namespace w803620.w013702.w312302
open MvPolynomial IntermediateField Set w740347.w196953.J w740347.Val
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n : ℕ}

theorem w630540 (O : ValuationSubring L) {π : O} (p0 : π ≠ 0) (p1 : ¬ IsUnit π) (h : ∀ x : O, x ≠ 0 → ∃ n : ℕ, O.valuation x = O.valuation π ^ n) :
    IsDiscreteValuationRing O := by
  have a : ∀ x : O, x ≠ 0 → ∃ n, Associated (π ^ n) x := fun x z => (h x z).imp fun n e => by
    obtain ⟨u, q⟩ := (O.valuation_eq_iff _ _).1 (e.trans (map_pow _ _ n).symm)
    exact ⟨u, Subtype.ext ((mul_comm _ _).trans q)⟩
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨π, ⟨p1, fun b c e => by_contra fun n => ?_⟩, fun {x} => a x⟩
  have d : ∀ x : O, x ≠ 0 → ¬ IsUnit x → π ∣ x := fun x z u => (a x z).elim fun m q =>
    (dvd_pow_self π fun w => u (associated_one_iff_isUnit.1 (by simpa [w] using q.symm))).trans q.dvd
  have := mul_dvd_mul (d b (left_ne_zero_of_mul (e ▸ p0)) fun u => n (.inl u)) (d c (right_ne_zero_of_mul (e ▸ p0)) fun u => n (.inr u))
  exact p1 (isUnit_of_dvd_one ((mul_dvd_mul_iff_left p0).1 (this.trans (e.symm.trans (mul_one π).symm).dvd)))

theorem w690420 (f : K →+* L) (O : ValuationSubring L) : (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 (((O.comap f).valuation_le_one_iff _).trans (O.valuation_le_one_iff _).symm)
variable (O : ValuationSubring K)
theorem v784864 (o : ∀ c, algebraMap k K c ∈ O) {x : K} (h : IsAlgebraic k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.isIntegral.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2
theorem w857491 {π : K} (p0 : π ≠ 0) (u : ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π) (M : ℕ) :
    ∀ x ∈ O, O.valuation π ^ M ≤ O.valuation x → ∃ r : ℕ, O.valuation x = O.valuation π ^ r := by
  induction M with
  | zero => exact fun x m h => ⟨0, (((O.valuation_le_one_iff x).2 m).trans_eq (pow_zero _).symm).antisymm h⟩
  | succ M ih =>
    intro x m h
    rcases ((O.valuation_le_one_iff x).2 m).eq_or_lt with e | l
    · exact ⟨0, e.trans (pow_zero _).symm⟩
    obtain ⟨r, e⟩ := ih (x / π) ((v759039 O p0).1 (u x l)) (by rwa [map_div₀, le_div_iff₀ (w893465 p0), ← pow_succ])
    exact ⟨r + 1, by rwa [map_div₀, div_eq_iff (w893465 p0).ne', ← pow_succ] at e⟩
theorem v279909 (h : ∀ π ≠ 0, O.valuation π < 1 → ∃ a, O.valuation a < 1 ∧ O.valuation π < O.valuation a) (m : ℕ) {G : K} (g : G ≠ 0) (l : O.valuation G < 1) :
    ∃ a ≠ 0, O.valuation a < 1 ∧ O.valuation G ≤ O.valuation a ^ m := by
  induction m with
  | zero => exact ⟨G, g, l, l.le.trans_eq (pow_zero _).symm⟩
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | p
    · exact ⟨G, g, l, (pow_one _).ge⟩
    obtain ⟨a, a0, a1, e⟩ := ih
    obtain ⟨b, w747348, q⟩ := h a a0 a1
    have w277002 := (Valuation.pos_iff _).1 (zero_le.trans_lt q)
    have f : ∀ c ≠ 0, O.valuation c < 1 → O.valuation b ≤ O.valuation c → O.valuation (a / b) ≤ O.valuation c → ∃ a ≠ 0, O.valuation a < 1 ∧
        O.valuation G ≤ O.valuation a ^ (m + 1) := fun c c0 c1 x y => ⟨c, c0, c1, e.trans ((pow_le_pow_left' (((congrArg _ (mul_div_cancel₀ a w277002).symm).trans
      (map_mul _ _ _)).trans_le (mul_le_mul' x y)) m).trans (by rw [← pow_two, ← pow_mul]; exact pow_le_pow_right_of_le_one' c1.le (by omega)))⟩
    exact (le_total (O.valuation (a / b)) (O.valuation b)).elim (f b w277002 w747348 le_rfl) fun x =>
      f _ (div_ne_zero a0 w277002) (by rwa [map_div₀, div_lt_one₀ (w893465 w277002)]) x le_rfl
theorem v777704 {u : Fin (n + 1) → K} (u0 : u 0 ≠ 0) (p : O.valuation (u 0) < 1)
    (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1) :
    AlgebraicIndependent k u ∧ ∀ P : MvPolynomial (Fin (n + 1)) k, P ≠ 0 → 0 ∉ P.vars → O.valuation (aeval u P) = 1 := by
  refine ⟨?_, fun P z h => ?_⟩
  · have a : AlgebraicIndependent k fun i : Fin n => u i.succ := algebraicIndependent_iff.2 fun P e => by_contra fun z => by simpa [e] using q P z
    have t := (a.option_iff_transcendental (u 0)).2 fun h => ((v759039 O u0).2 (one_div (u 0) ▸ v784864 O (fun c => by
      obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k _ c.1).1 c.2
      rw [← O.valuation_le_one_iff, show algebraMap _ K c = _ from e, map_div₀]
      by_cases x : P = 0 <;> by_cases y : Q = 0 <;> simp [x, y, q]) (isAlgebraic_adjoin_iff.2 h).inv)).not_gt (by rwa [map_one])
    convert t.comp _ (finSuccEquiv n).injective using 1
    exact funext (Fin.forall_fin_succ.2 ⟨by simp, fun i => by simp⟩)
  · obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P Fin.succ (Fin.succ_injective n) fun i m => Fin.exists_succ_eq.2 fun e => h (e ▸ m)
    rw [aeval_rename]
    exact q Q fun e => z (by rw [e, map_zero])
variable {O} {D : Fin n → Derivation k K K}
theorem w560522 {u : Fin n → K} (h : ∀ j, u j ≠ 0) : w707046 D u = (∏ j, u j) * w526082 D u := by
  rw [← Matrix.det_mul_column, w707046, ← Matrix.det_transpose]
  exact congrArg _ (Matrix.ext fun i a => (mul_div_cancel₀ _ (h i)).symm)
theorem w426023 {u : Fin n → K} (h : w707046 D u ≠ 0) (j : Fin n) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])
theorem w253013 {O₁ : ValuationSubring K} (w504903 : ∀ b ≠ 0, O₁.valuation b < 1 → Top O b) {m : ℕ} (m0 : 0 < m) {g a : K} {h : Fin n → K} (w586492 : g ≠ 0)
    (a1 : O₁.valuation a < 1) (l : O₁.valuation g ≤ O₁.valuation (a * w526082 D h) ^ m) : ∃ u : Fin n → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ 1 * O.valuation (w707046 D u) ^ m := by
  rw [← map_pow] at l
  have z := (Valuation.pos_iff _).1 ((w893465 w586492).trans_le l)
  obtain ⟨a0, h0⟩ := mul_ne_zero_iff.1 (ne_zero_pow m0.ne' z)
  obtain ⟨c, c0, c1, e⟩ : ∃ c ≠ 0, O₁.valuation c < 1 ∧ O.valuation g ≤ (O.valuation c * O.valuation (w526082 D h)) ^ m := by
    by_cases b : g / (a * w526082 D h) ^ m ∈ O
    · exact ⟨a, a0, a1, by simpa only [map_pow, map_mul] using (v759039 O z).2 b⟩
    refine ⟨a * (g / (a * w526082 D h) ^ m), mul_ne_zero a0 (div_ne_zero w586492 z), (map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le a1 ((O₁.valuation_le_one_iff _).2 ((v759039 O₁ z).1 l))), ?_⟩
    rw [map_mul, mul_right_comm, ← map_mul, mul_pow, ← map_pow]
    exact ((congrArg _ (mul_div_cancel₀ g z).symm).trans (map_mul _ _ _)).trans_le
      (mul_le_mul_right (le_self_pow₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 b)).le m0.ne') _)
  obtain ⟨u, p, q⟩ := (w504903 c c0 c1).v241572 (E := ⊤) (D := D) trivial (fun _ => trivial) h0
  refine ⟨u, fun i => (O.valuation_le_one_iff _).1 (p i).2.le, e.trans ?_⟩
  rw [one_mul, w560522 fun i => (Valuation.pos_iff _).1 (one_pos.trans_eq (p i).2.symm), map_mul, map_prod, Finset.prod_eq_one fun i _ => (p i).2, one_mul]
  exact pow_le_pow_left' q m
theorem v105279 [CharZero k] [IsAlgClosed L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {D' : Fin n → Derivation k L L}
    (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) {m : ℕ} {g : K} (h : ∀ U : ValuationSubring L, (∀ c, algebraMap k L c ∈ U) → U ≠ ⊤ →
      ∃ ζ, w526082 D' ζ ≠ 0 ∧ U.valuation (algebraMap K L g) < U.valuation (w526082 D' ζ) ^ m) (o : ∀ c, algebraMap k K c ∈ O) (ne : O ≠ ⊤) :
    ∃ h, O.valuation g < O.valuation (w526082 D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨U, e⟩ := w451013 (algebraMap K L) O.valuation
  have w470490 : ∀ x, algebraMap K L x ∈ U ↔ x ∈ O := fun x => (U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _))
  have o' : ∀ c, algebraMap k L c ∈ U := fun c => IsScalarTower.algebraMap_apply k K L c ▸ (w470490 _).2 (o c)
  obtain ⟨ζ, z, l⟩ := h U o' fun t => ne (eq_top_iff.2 fun x _ => (w470490 x).1 (t.ge (ValuationSubring.mem_top _)))
  obtain ⟨h, -, l'⟩ := v202846 (O := U) (T := (univ : Set K)) (fun a => v231836 D' (algebraMap K L a)) (v231836 D' ∘ ζ) (fun i => w050328 (K := K)
    (fun m => by simpa using o' (m : k)⁻¹) (fun a => Submodule.subset_span ⟨a, trivial, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic (ζ i))) z
  refine ⟨h, e.lt_iff_lt.1 (l.trans_le ((pow_le_pow_left' (l'.trans_eq (congrArg _ ?_)) m).trans_eq (map_pow (U.valuation.comap (algebraMap K L)) _ m).symm))⟩
  exact (congrArg _ (Matrix.ext fun i a => (congrArg (· / _) (c a _)).trans (map_div₀ _ _ _).symm)).trans ((algebraMap K L).map_det _).symm

end w803620.w013702.w312302
