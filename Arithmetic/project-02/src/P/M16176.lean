module
public import P.M01369
public import P.M33921

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e)

omit C in
theorem w537763 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.v911682))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem w548443 (c : s.σ.Γ) : Transcendental X.F (C.w940468 c) :=
  (C.w400542 c).w342427.transcendental

theorem w464622 (c : s.σ.Γ) :
    w093574 X.v911682 (algebraMap X.K X.L (C.w940468 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (w093574 X.F X.x (C.w940468 c)) = 1 := by
  have hx := w798476 X.v911682 X.L X.transcendental
  have hu := w798476 X.v911682 X.L (C.w548443 c)
  rw [w567621 X.v911682 X.L X.transcendental, mul_comm, ← w534764 hx hu, w853243 hx]

theorem w704476 (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.w383416 (C.w940468 c) (C.w225255 c) (C.G c) k w N) :
    w916766 (algebraMap X.K X.L (C.w940468 c)) (algebraMap X.K X.L (C.w225255 c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.v911682))) s.σ.w095456 k
        (N.map (mapRingHom (algebraMap X.F X.v911682))) =
      algebraMap X.K X.L w * w093574 X.v911682 (algebraMap X.K X.L (C.w940468 c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.w400542 c).v915263
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.w464622 c
  have hP' : algebraMap X.K X.L (C.v969489 c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [w916766, derivative_map, w537763, w537763,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (w093574 X.v911682 (algebraMap X.K X.L (C.w940468 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (w093574 X.F X.x (C.w940468 c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.w095456 = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.w940468 c) (C.w225255 c) N))) * h3 +
    w093574 X.v911682 (algebraMap X.K X.L (C.w940468 c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem w483266 (u : Fin 3 → X.K) :
    w125730 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (w125730 u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem w839381 (u : Fin 3 → X.K) :
    w949413 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (w949413 u) :=
  (map_div₀ _ _ _).symm

theorem w906391 {Nf : s.σ.w380327 → X.F[X][Y]} {W : s.σ.w380327 → X.K} (u : s.σ.w380327)
    (hN : X.w383416 (C.w940468 s.σ.w827718) (C.w225255 s.σ.w827718) (C.G s.σ.w827718) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.w000012 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.v911682))) u =
      algebraMap X.K X.L (W u) *
        w093574 X.v911682 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.w704476 _ hN

theorem v130188 {Nf : s.σ.w380327 → X.F[X][Y]} {W : s.σ.w380327 → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.w404988 (s.σ.wt u))
    (hN : ∀ u, X.w383416 (C.w940468 s.σ.w827718) (C.w225255 s.σ.w827718) (C.G s.σ.w827718) (s.σ.wt u)
      (W u) (Nf u))
    (w003287 : ∀ c j, W (s.σ.s c j) = t • w816767 e (la c) j) :
    s.σ.v420879 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.v911682))) ∧
      (∀ c, s.σ.w940468 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.v911682))) c = algebraMap X.K X.L (C.w940468 c)) ∧
      ∀ c, s.σ.w225255 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.v911682))) c = algebraMap X.K X.L (C.w225255 c) := by
  have hu0 := C.w548443 s.σ.w827718
  have w291209 : ∀ c j, s.σ.w462496 (algebraMap X.K X.L (C.w940468 s.σ.w827718))
      (algebraMap X.K X.L (C.w225255 s.σ.w827718)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.v911682))) c j =
      algebraMap X.F X.v911682 t • (algebraMap X.K X.L (w816767 e (la c) j) *
        w093574 X.v911682 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.w906391 (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.w778034 c j, w003287 c j] at h
    rw [v088177.w462496, ← s.σ.w778034 c j]
    refine h.trans ?_
    rw [s.σ.w778034 c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.v911682 X.L]
    ring
  have hmem : ∀ u, s.σ.w000012 (algebraMap X.K X.L (C.w940468 s.σ.w827718))
      (algebraMap X.K X.L (C.w225255 s.σ.w827718)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.v911682))) u ∈
      w943667 X.v911682 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (s.σ.wt u) := by
    intro u
    rw [C.w906391 u (hN u), ← w567621 X.v911682 X.L hu0, ← map_pow, ← map_mul]
    exact (w955069 X.transcendental hu0).1 (hW u)
  have key := v088177.w821392 (k := X.v911682) (K := X.L) (σ := s.σ) X.w858492
    (w798476 X.v911682 X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (w816767 e (la c) j))
    (fun c => C.w400542 c) (w483266 _).symm (w839381 _).symm
    ((_root_.map_ne_zero _).2 ht) w291209 hmem
    (fun P => by simpa only [w483266, w839381] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (w483266 _), fun c => (key.2.2 c).trans (w839381 _)⟩

theorem w496946 {x' : s.σ.w420227 → X.v911682}
    (hx : v088177.w847755 x' (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718)))
    (hG : ∀ c, v088177.w399135 x' c = (C.G c).map (mapRingHom (algebraMap X.F X.v911682)))
    (hcx : ∀ c, s.σ.w940468 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718))
      (v088177.w399135 x') (v088177.w872776 x') c = algebraMap X.K X.L (C.w940468 c))
    (w924030 : ∀ c, s.σ.w225255 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L (C.w225255 s.σ.w827718))
      (v088177.w399135 x') (v088177.w872776 x') c = algebraMap X.K X.L (C.w225255 c))
    {u : s.σ.w380327} {w : X.K} {Nf : X.F[X][Y]} (w070485 : v088177.w872776 x' u = Nf.map (mapRingHom (algebraMap X.F X.v911682)))
    (hN : X.w383416 (C.w940468 s.σ.w827718) (C.w225255 s.σ.w827718) (C.G s.σ.w827718) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : v088177.w136368 x' c u = M.map (mapRingHom (algebraMap X.F X.v911682))) :
    aevalAeval (C.w940468 c) (C.w225255 c) M * w093574 X.F X.x (C.w940468 c) ^ s.σ.wt u =
      w * C.v969489 c ^ (s.σ.wt u * s.σ.w095456) := by
  have hns : s.σ.w000012 (algebraMap X.K X.L (C.w940468 s.σ.w827718))
      (algebraMap X.K X.L (C.w225255 s.σ.w827718)) (v088177.w399135 x') (v088177.w872776 x') u =
      algebraMap X.K X.L w *
        w093574 X.v911682 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [v088177.w000012, v088177.w777204]
    rw [w070485, hG]
    exact C.w704476 _ hN
  have h := hx.w881421 c u
  rw [hns, hcx, w924030, hM, hG, derivative_map, w537763, w537763] at h
  have hx0 := w798476 X.v911682 X.L X.transcendental
  have hξ := w798476 X.v911682 X.L (C.w548443 s.σ.w827718)
  rw [w534764 hξ hx0 (algebraMap X.K X.L (C.w940468 c)),
    ← w567621 X.v911682 X.L X.transcendental (C.w940468 c)] at h
  have hδ : w093574 X.v911682 (algebraMap X.K X.L (C.w940468 s.σ.w827718)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.w464622 s.σ.w827718)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end w433795

end w439130.w250134
