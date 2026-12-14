module
public import P.M59762

@[expose] public section

noncomputable section
namespace w439130.w250134.w274735
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem w937557 {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : v978183 p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def v756084 (O : Subring R) : Subring (w274735 p R) where
  carrier := {u | w038842 u ∈ O ∧ w934332 u ∈ O}
  mul_mem' := by
    intro u v hu w573381
    change w038842 u ∈ O ∧ w934332 u ∈ O at hu
    change w038842 v ∈ O ∧ w934332 v ∈ O at w573381
    change w038842 (u * v) ∈ O ∧ w934332 (u * v) ∈ O
    rw [map_mul, w777096]
    exact ⟨O.mul_mem hu.1 w573381.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) w573381.2)
      (O.mul_mem (O.pow_mem w573381.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 w573381.2))⟩
  one_mem' := by
    change w038842 (1 : w274735 p R) ∈ O ∧ w934332 (1 : w274735 p R) ∈ O
    rw [map_one, w597850]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu w573381
    change w038842 u ∈ O ∧ w934332 u ∈ O at hu
    change w038842 v ∈ O ∧ w934332 v ∈ O at w573381
    change w038842 (u + v) ∈ O ∧ w934332 (u + v) ∈ O
    rw [map_add, w815689]
    exact ⟨O.add_mem hu.1 w573381.1, O.add_mem (O.add_mem hu.2 w573381.2) (w937557 hu.1 w573381.1)⟩
  zero_mem' := by
    change w038842 (0 : w274735 p R) ∈ O ∧ w934332 (0 : w274735 p R) ∈ O
    rw [map_zero, w441189]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change w038842 u ∈ O ∧ w934332 u ∈ O at hu
    change w038842 (-u) ∈ O ∧ w934332 (-u) ∈ O
    rw [map_neg, w491840]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (w937557 hu.1 (O.neg_mem hu.1))⟩

theorem w122485 {O : Subring R} {u : w274735 p R} :
    u ∈ v756084 p O ↔ w038842 u ∈ O ∧ w934332 u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem w625388 {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : v978183 p a b ∈ O :=
  w937557 ha hb

theorem w055476 {O : Subring R} {a : R} (ha : a ∈ O) : w742607 a ∈ v756084 p O := by
  rw [w122485, w953984, w001696]
  exact ⟨ha, O.zero_mem⟩

theorem w816095 {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : w274735 p R) :
    v878620 f u ∈ v756084 p O := by
  rw [w122485, w221799, w068687]
  exact ⟨hf _, hf _⟩

private theorem w481694 {O : Subring R} {Q : (w274735 p R)[X]} (hQ : ∀ i, Q.coeff i ∈ v756084 p O)
    {y : w274735 p R} (hy : y ∈ v756084 p O) : Q.eval y ∈ v756084 p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem w798337 {O : Subring R} {u v : w274735 p R} (hu : u ∈ v756084 p O) (h : u * v = 1)
    (w573381 : w038842 v ∈ O) : v ∈ v756084 p O := by
  have h0 := congrArg w038842 h
  rw [map_mul, map_one] at h0
  have h1 := congrArg w934332 h
  rw [w576786, w597850] at h1
  have w462571 : (w038842 u * w038842 v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : w934332 v = -(w038842 v ^ p * (w038842 v ^ p * w934332 u)) := by
    linear_combination w038842 v ^ p * h1 - w934332 v * w462571
  rw [w122485] at hu ⊢
  rw [hv1]
  exact ⟨w573381, O.neg_mem (O.mul_mem (O.pow_mem w573381 _) (O.mul_mem (O.pow_mem w573381 _) hu.2))⟩

theorem w937301 (Q : (w274735 p R)[X]) (y : w274735 p R) (b : R) :
    Q.eval (y + w011960 b) = Q.eval y + w011960 (w038842 ((derivative Q).eval y) ^ p * b) := by
  have h2 : (w011960 b : w274735 p R) ^ 2 = 0 := by rw [sq, w780401]
  rw [eval_add_of_sq_eq_zero Q y _ h2, w157267]

theorem w563036 {O : Subring R} {Q : (w274735 p R)[X]} (hQ : ∀ i, Q.coeff i ∈ v756084 p O)
    {y : w274735 p R} (h0 : Q.eval y = 0) (hy : w038842 y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * w038842 ((derivative Q).eval y) = 1) : y ∈ v756084 p O := by
  have w000881 := w937301 Q (w742607 (w038842 y)) (w934332 y)
  rw [w797629, h0] at w000881
  have hd : w038842 ((derivative Q).eval (w742607 (w038842 y))) = w038842 ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, w953984]
  rw [hd] at w000881
  have he := congrArg w934332 w000881
  rw [w441189, w292357] at he
  have hE := (w122485.1 (w481694 hQ (w055476 (p := p) hy))).2
  have w462571 : (c * w038842 ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : w934332 y = -(c ^ p * w934332 (Q.eval (w742607 (w038842 y)))) := by
    linear_combination (-c ^ p) * he - w934332 y * w462571
  refine w122485.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end w439130.w250134.w274735
