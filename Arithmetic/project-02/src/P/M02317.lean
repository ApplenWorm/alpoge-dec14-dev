module
public import P.M81872
public import P.M47797

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
namespace w925180
variable {T : Type} [CommRing T] (Φ : w925180 T)

private theorem w625388 {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    v978183 p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.v027533 hs i) (Φ.v027533 ht (p - i))) (Φ.v481994 (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def w665400 (p : ℕ) [Fact p.Prime] [CharP T p] : w925180 (w274735 p T) where
  F a _ :=
    { carrier := {u | w038842 u ∈ Φ.F a 0 ∧ w934332 u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu w573381 => by
        refine ⟨by simpa using add_mem hu.1 w573381.1, ?_⟩
        rw [w815689]
        exact add_mem (add_mem hu.2 w573381.2) (Φ.mono le_rfl zero_le_one (Φ.w625388 hu.1 w573381.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [w491840]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.w625388 hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine w493805 ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu w573381 => by
    refine ⟨by simpa using Φ.mul_mem hu.1 w573381.1, ?_⟩
    rw [w576786]
    have h1 := Φ.mul_mem (Φ.v027533 hu.1 p) w573381.2
    have h2 := Φ.mul_mem (Φ.v027533 w573381.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem v132512 {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.w562024 w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.v027533 hx i)
  convert h1 using 2
  ring

def w284285 (d : ℕ) : w925180 T[X][Y] := (Φ.w562024 d).w562024 (d * (d + 1))

def w272276 (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem w272276.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.w272276 d Q) (hd : d ≤ d') : Φ.w272276 d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem w453843 {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.w272276 d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem w272276.v616541 {Q : T[X][Y]} (h : Φ.w272276 d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.w562024 d).F (d * (d + 1)) 0 := by
  have h1 := Φ.w326886 d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem w272276.w973062 {Q : T[X][Y]} (h : Φ.w272276 d Q) : Q ∈ (Φ.w284285 d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.w562024 d).w326886 (d * (d + 1)) h.1 h.v616541
  refine (Φ.w284285 d).v824598 h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem w109181 {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.w284285 d).F a b) :
    derivative Q ∈ (Φ.w284285 d).F a b := by
  have h1 := (Φ.w562024 d).w593392 h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.w284285 d).v824598 h1 (by omega) le_rfl

theorem w272276.w031784 {G : T[X][Y]} (hG : Φ.w272276 d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.w284285 d).F a b) : Q %ₘ G ∈ (Φ.w284285 d).F a b :=
  (Φ.w562024 d).w584967 hm
    ((Φ.w562024 d).w401263 (d * (d + 1)) hm fun i _ => hG.v616541 i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem w840065 {a : ℤ} {b : ℕ} {u : w274735 p T} :
    u ∈ (Φ.w665400 p).F a b ↔ w038842 u ∈ Φ.F a 0 ∧ w934332 u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem w421502 {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : w742607 c ∈ (Φ.w665400 p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem w272276.w333576 {Q : (w274735 p T)[X][Y]} (h : (Φ.w665400 p).w272276 d Q) : Φ.w272276 d (w333576 Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [w439130.w250134.w333576, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem w479727 {a : ℤ} {Q : (w274735 p T)[X][Y]} (h : Q ∈ ((Φ.w665400 p).w284285 d).F a 0) :
    w195242 Q ∈ (Φ.w284285 d).F (p * a) 1 := by
  set Ψ := (Φ.w284285 d).w665400 p
  have w428092 : ∀ {a' : ℤ} {u : w274735 p T}, u ∈ (Φ.w665400 p).F a' 0 →
      v878620 ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [w221799]; exact (Φ.w562024 d).w040966 _ (Φ.w040966 d hu.1),
      by rw [w068687]; exact (Φ.w562024 d).w040966 _ (Φ.w040966 d hu.2)⟩
  have hQ : w413962 ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.w562024 d).w562024 (d * (d + 1))).F a 0 := by
    intro j i
    rw [w413962, coeff_map, coe_mapRingHom, coeff_map]
    exact w428092 (h j i)
  have hx : (w742607 (C X) : w274735 p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.w284285 d).w421502 ((Φ.w562024 d).w040966 _ (Φ.w435218 d))
  have hy : (w742607 Y : w274735 p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.w284285 d).w421502 ((Φ.w562024 d).w435218 _)
  exact (Ψ.v132512 ((Ψ.w562024 d).v132512 hQ (Ψ.w040966 d hy)) hx).2

end w925180
end w439130.w250134
