module
public import P.M20197
public import P.M90689
public import P.M08724
public import P.M09498

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K]
  [CharP K p] [CommRing A] [Algebra (w274735 p k) A] {σ : v088177} {x : σ.w420227 → w274735 p k}
  {M : w794575 p k K A} {z : A}

namespace v088177

abbrev w356867 {ι : Type} (x : ι → w274735 p k) : ι → k := fun l => w038842 (x l)

def w186083 (x : σ.w420227 → w274735 p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (w872776 x (σ.s a.1 a.2))

structure w776175 (x : σ.w420227 → w274735 p k) (M : w794575 p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (w197318 x) = 0
  w630916 : w847755 (w356867 x) M.v929462 (M.red z)

omit [IsAlgClosed k] in
theorem w200209 (x : σ.w420227 → w274735 p k) (c : σ.Γ) :
    w333576 (w399135 x c) = w399135 (w356867 x) c := (w009146 w038842 x c).symm

omit [IsAlgClosed k] in
theorem w993234 (x : σ.w420227 → w274735 p k) (c : σ.Γ) (s : σ.w380327) :
    w333576 (w136368 x c s) = w136368 (w356867 x) c s := (w415323 w038842 x c s).symm

omit [IsAlgClosed k] [CharP K p] [w523590 k K] in
private theorem w042376 (c : σ.Γ) (j : Fin 3) :
    M.red (w186083 x M.coord z (c, j)) =
      aevalAeval M.v929462 (M.red z) (w872776 (w356867 x) (σ.s c j)) := by
  rw [w186083, M.w920808, w993234]

omit [IsAlgClosed k] [CharP K p] [w523590 k K] in
private theorem w907219 (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.w673880 (w399135 x) (w872776 x) c)) =
      aevalAeval M.v929462 (M.red z) (σ.w673880 (w399135 (w356867 x)) (w872776 (w356867 x)) c) := by
  have e1 : (fun c => (w399135 x c).map (mapRingHom w038842)) = w399135 (w356867 x) :=
    funext fun c => (w009146 w038842 x c).symm
  have e2 : (fun s => (w872776 x s).map (mapRingHom w038842)) = w872776 (w356867 x) :=
    funext fun s => (w415323 w038842 x σ.w827718 s).symm
  rw [M.w920808, w333576, ← w894855, e1, e2]

private theorem w115952 {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [w523590 k K] in
theorem Core.w893438 (h : Core x) {ξ υ : K} (hA : w847755 (w356867 x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (w274735 p k) A) (M : w794575 p k K A) (z : A),
      M.v929462 = ξ ∧ M.red z = υ ∧ w776175 x M z := by
  obtain ⟨w618899, -, hy⟩ := hA.tov420879.w915059.w761204
  have e := w200209 x σ.w827718
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := w414047 (G := w197318 x) (x := ξ) (y := υ)
    (by rw [e]; exact w618899.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace w776175

variable (h : w776175 x M z)
include h

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w346957 : w903725 k M.v929462 :=
  h.w630916.tov420879.w915059.w761204.2.1

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w054026 (c : σ.Γ) : M.red (w186083 x M.coord z (c, 0)) ≠ 0 := by
  rw [w042376]
  intro e
  apply h.w630916.tov420879.w915059.ne_zero c
  simp only [w462496, w777204, w916766, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w992524 (c : σ.Γ) : IsUnit (w186083 x M.coord z (c, 0)) :=
  M.w945283 _ (h.w054026 c)

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w567447 (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.w673880 (w399135 x) (w872776 x) c)) := by
  refine M.w945283 _ ?_
  rw [w907219]
  intro e
  apply (h.w630916.tov420879.w667821 c).w161028
  rw [← h.w630916.tov420879.w915059.w237724 c, w777204, w916766, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w628875 (c : σ.Γ) (j : Fin 3) :
    w186083 x M.coord z (c, j) * Ring.inverse (w186083 x M.coord z (c, 0)) *
      aevalAeval M.coord z (w872776 x (σ.s c 0)) = aevalAeval M.coord z (w872776 x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (w872776 x (σ.s c 0)) = w186083 x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.w992524 c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w800836 (c : σ.Γ) (j : Fin 3) :
    M.red (w186083 x M.coord z (c, j) * Ring.inverse (w186083 x M.coord z (c, 0))) =
      σ.w462496 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) c j /
        σ.w462496 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) c 0 := by
  have hy := h.w630916.tov420879.w915059.w761204.2.2
  rw [map_mul, M.w819424, w042376, w042376, ← div_eq_mul_inv]
  simp only [w462496, w777204, w916766]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def w667821 (h : w776175 x M z) (c : σ.Γ) : w038900 M (w186083 x M.coord z) where
  x := w186083 x M.coord z (c, 1) * Ring.inverse (w186083 x M.coord z (c, 0))
  y := w186083 x M.coord z (c, 2) * Ring.inverse (w186083 x M.coord z (c, 0))
  s := w186083 x M.coord z (c, 0)
  G := w399135 x c
  Q a := w136368 x c (σ.s a.1 a.2) * w062203 x c
  N := 4 * σ.w095456 + 1
  monic := w024196 x c
  aeval_eq_zero := (h.core.w498112 h.aeval_eq_zero (h.w628875 c 1) (h.w628875 c 2)
    (h.w992524 c) (h.w567447 c)).1
  w973594 := Submodule.subset_span ⟨(c, 0), rfl⟩
  w443503 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.w992524 c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  w894113 := h.w054026 c
  w881421 := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.w498112 h.aeval_eq_zero (h.w628875 c 1)
      (h.w628875 c 2) (h.w992524 c) (h.w567447 c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.w778034] at ha hs
    rw [map_mul]
    exact w115952 ha hs hU
  w477668 := by
    rw [h.w800836 c 1, h.w800836 c 2]
    exact (h.w630916.tov420879.w915059.w284285 c).w477668
  w346957 := by
    rw [h.w800836 c 1]
    exact h.w630916.tov420879.w915059.w346957 c

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w820473 (c : σ.Γ) : (h.w667821 c).G = w399135 x c := rfl

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w090643 (c : σ.Γ) : M.red (h.w667821 c).x =
    σ.w940468 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) c :=
  h.w800836 c 1

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w130386 (c : σ.Γ) : M.red (h.w667821 c).y =
    σ.w225255 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) c :=
  h.w800836 c 2

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w701259 : (h.w667821 σ.w827718).x = M.coord ∧ (h.w667821 σ.w827718).y = z := by
  have ev : ∀ {B B' : (w274735 p k)[X][Y]}, w197318 x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.w992524 σ.w827718
  have e1 := ev h.core.w514982
  have e2 := ev h.core.w983083
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (w872776 x (σ.s σ.w827718 1)) *
      Ring.inverse (aevalAeval M.coord z (w872776 x (σ.s σ.w827718 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (w872776 x (σ.s σ.w827718 0))) hu, mul_one]
  · show aevalAeval M.coord z (w872776 x (σ.s σ.w827718 2)) *
      Ring.inverse (aevalAeval M.coord z (w872776 x (σ.s σ.w827718 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (w872776 x (σ.s σ.w827718 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w765298 (c : σ.Γ) (P : v921748 k K) : (h.w667821 c).w767388 P ↔
    σ.w044132 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) c P := by
  rw [w038900.w767388, h.w090643, h.w130386, h.w820473, w200209]

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w188078 (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (w872776 x s) =
    aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, w573381⟩ := h.core.w498112 h.aeval_eq_zero (h.w628875 c 1)
    (h.w628875 c 2) (h.w992524 c) (h.w567447 c)
  exact ⟨κ, hκ, w573381⟩

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w253531 (c c' : σ.Γ) :
    (h.w667821 c').x * aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s c' 0)) =
      aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, w573381⟩ := h.w188078 c
  have h0 := w573381 (σ.s c' 0)
  have h1 := w573381 (σ.s c' 1)
  rw [σ.w778034] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.w628875 c' 1

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w284972 (P : v921748 k K) : ∃ c, (h.w667821 c).w767388 P := by
  rcases h.w630916.tov420879.cover P with hP | hP
  · exact ⟨_, (h.w765298 _ P).2 hP⟩
  · exact ⟨_, (h.w765298 _ P).2 hP⟩

theorem w705138 (P : v921748 k K) : M.w636625 (w186083 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.w284972 P
  exact hc.w705138 h.w346957

theorem w463788 : Nonempty (w901597 M (w186083 x M.coord z)) :=
  w439130.w250134.w463788 fun P => by
    obtain ⟨c, hc⟩ := h.w284972 P
    exact hc.v131253

end w776175

end v088177

end w439130.w250134
