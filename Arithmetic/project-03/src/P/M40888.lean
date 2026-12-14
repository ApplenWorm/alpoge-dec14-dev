module
public import P.M75674
public import P.M02317

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : w925180 T} {d : ℕ}

theorem w846229 {G num den : (w274735 p T)[X][Y]} (hG : (Φ.w665400 p).w272276 d G)
    (hnum : (Φ.w665400 p).w272276 d num) (hden : (Φ.w665400 p).w272276 d den) :
    w306567 G num den ∈ (Φ.w284285 d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have w418967 : ∀ {Q : (w274735 p T)[X][Y]}, (Φ.w665400 p).w272276 d Q →
      w333576 Q ^ p ∈ (Φ.w284285 d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.w284285 d).v824598 ((Φ.w284285 d).v027533 h.w333576.w973062 p) le_rfl (by simp)
  have w197245 : ∀ {Q : (w274735 p T)[X][Y]}, (Φ.w665400 p).w272276 d Q →
      derivative (w333576 Q) ^ p ∈ (Φ.w284285 d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.w284285 d).v824598 ((Φ.w284285 d).v027533 (w925180.w109181 h.w333576.w973062) p) le_rfl
      (by simp)
  have w799057 : ∀ {Q : (w274735 p T)[X][Y]}, (Φ.w665400 p).w272276 d Q →
      w060111 G Q ∈ (Φ.w284285 d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold w060111
    refine sub_mem ?_ ?_
    · exact (Φ.w284285 d).v824598 ((Φ.w284285 d).mul_mem (w197245 hG) (w925180.w479727 h.w973062))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.w284285 d).v824598 ((Φ.w284285 d).mul_mem (w197245 h) (w925180.w479727 hG.w973062))
        (le_of_eq (by ring)) le_rfl
  unfold w306567
  refine sub_mem ?_ ?_
  · exact (Φ.w284285 d).v824598 ((Φ.w284285 d).mul_mem (w799057 hnum) (w418967 hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.w284285 d).v824598 ((Φ.w284285 d).mul_mem (w799057 hden) (w418967 hnum)) (le_of_eq (by ring)) le_rfl

structure w014759.w272276 (D : w014759 p T) (Φ : w925180 T) (d : ℕ) : Prop where
  G : (Φ.w665400 p).w272276 d D.G
  num : (Φ.w665400 p).w272276 d D.num
  den : (Φ.w665400 p).w272276 d D.den
  n : Φ.w272276 d (C D.n)
  m : Φ.w272276 d (C D.m)
  a : Φ.w272276 d (C D.a)
  U : Φ.w272276 d D.U

theorem w014759.w070338 {D : w014759 p T} (hD : D.w272276 Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.w284285 d).F c 0) (r : ℕ) :
    D.v080867 B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have w492960 : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have w793207 := hD.G.w333576
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.w374670 B r * derivative (w333576 D.G) ∈ (Φ.w284285 d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.w284285 d).mul_mem ((Φ.w284285 d).mul_mem ((Φ.w284285 d).mul_mem
      ((Φ.w284285 d).mul_mem hB (w846229 hD.G hD.num hD.den)) ((Φ.w284285 d).v027533 hD.U.w973062 p))
      ((Φ.w284285 d).mul_mem ((Φ.w284285 d).v027533 hD.a.w973062 (3 * p))
        ((Φ.w284285 d).v027533 hD.n.w973062 (2 * p - r)))) (w925180.w109181 w793207.w973062)
    rw [w014759.w374670, hC]
    refine (Φ.w284285 d).v824598 h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right w492960 hD0, mul_le_mul_of_nonneg_right hp hD0]
  have w035530 := w793207.w031784 (w312797 hG) hM
  have w639332 := (Φ.w562024 d).w315286 w035530 ((w333576 D.G).natDegree - 1)
  obtain ⟨-, w171211⟩ := hD.m
  have w118301 : D.m ∈ (Φ.w562024 d).F (d * D.m.natDegree) 0 :=
    Φ.w401263 d hm fun i _ => by simpa using (w171211 0).2 i
  have hmp : D.m ^ p ∈ (Φ.w562024 d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.w562024 d).v824598 ((Φ.w562024 d).v027533 w118301 p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.w315286 (Φ.w584967 (hm.pow p) hmp w639332) _

end w439130.w250134
