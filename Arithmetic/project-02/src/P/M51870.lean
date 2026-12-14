module
public import P.M54927
public import P.M44045
public import P.M83537
public import P.M20325

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

namespace w194980

variable {g d : ℕ} (X : w194980 g d) {c : ℕ}

abbrev w692453 : w385141 X.v911682 X.L := ((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L X.x)

def w889952 {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  w788771 X.w692453 (fun i => algebraMap X.K X.L (w816767 e la i))
    (G.map (mapRingHom (algebraMap X.F X.v911682)))

def v665085 {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : v921748 X.v911682 X.L,
    w966096 (algebraMap X.K X.L (w125730 (w816767 e la))) (algebraMap X.K X.L (w949413 (w816767 e la)))
      (G.map (mapRingHom (algebraMap X.F X.v911682))) P ∨
    w966096 (algebraMap X.K X.L (w125730 (w816767 e la'))) (algebraMap X.K X.L (w949413 (w816767 e la')))
      (G'.map (mapRingHom (algebraMap X.F X.v911682))) P

structure w383416 (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  w641877 : w856334 (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * w093574 X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem w330641 :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.v911682)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.v911682).injective)

private theorem w813183 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.v911682))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem w416767 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (w125730 s) = w125730 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem w809383 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (w949413 s) = w949413 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem w158132 : w903725 X.v911682 (algebraMap X.K X.L X.x) :=
  w798476 X.v911682 X.L X.transcendental

theorem w414592 (hg : 2 ≤ g) : X.w692453.degree = (8 * g - 8 : ℕ) := by
  have hd := (w408814 (w158132 (X := X))).1
  rw [X.w858492] at hd
  rw [w692453, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem w722363 (i : Fin 3) :
    algebraMap X.K X.L (w816767 e la i) = w816767 (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [w816767, w807636, map_sum]

theorem w189948 {G₁ : X.v911682[X][Y]}
    (h : w788771 X.w692453 (w816767 (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.v911682)) = G₁ ∧ X.w889952 e la G := by
  have hm : w816767 (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (w816767 e la i) :=
    funext fun i => (w722363 i).symm
  rw [hm] at h
  have hp := h.w284285
  rw [← w416767, ← w809383] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.w691511 (F := X.F)
  exact ⟨G₀, hG₀, by rw [w889952, hG₀]; exact h⟩

theorem w889952.w342427 (h : X.w889952 e la G) :
    w309741 (w125730 (w816767 e la)) (w949413 (w816767 e la)) G := by
  have hc : w788771 _ _ _ := h
  have hp := hc.w284285
  rw [← w416767, ← w809383] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.w691511 (F := X.F)
  rwa [w330641 hG₀] at h₀

theorem w889952.v416253 (hg : 2 ≤ g) (h : X.w889952 e la G) : G.natDegree = 8 * g - 8 := by
  have hc : w788771 _ _ _ := h
  have := hc.v416253
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective),
    w414592 hg] at this
  exact_mod_cast this

theorem w889952.w641877 (hg : 2 ≤ g) (h : X.w889952 e la G) : w856334 (8 * g - 8) G := by
  have hc : w788771 _ _ _ := h
  have ht := hc.w639936
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective),
    h.v416253 hg] at ht
  exact ht.v074346 (algebraMap X.F X.v911682).injective

theorem w889952.v915263 (h : X.w889952 e la G) : w816767 e la 0 ≠ 0 ∧
    aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (derivative G) ≠ 0 ∧
    w093574 X.F X.x (w125730 (w816767 e la)) ≠ 0 := by
  have hc : w788771 _ _ _ := h
  have hy := hc.w284285.w417036.2 hc.w346957
  rw [← w416767, ← w809383, derivative_map, w813183] at hy
  have hx := (w646193 w158132).1 hc.w346957
  rw [← w416767, ← w567621 X.v911682 X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.v915263.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem w549987 (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.w404988 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.w889952 e la G ∧ X.w889952 e la' G' ∧
      X.v665085 e la la' G G' ∧
      ∀ P : v921748 X.v911682 X.L, P.v121985 (algebraMap X.K X.L (w816767 e la 0)) + X.w692453 P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : w816767 (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (w816767 e la i) := funext fun i => (w722363 i).symm
  have w681963 : Submodule.span X.v911682 (Set.range fun a => algebraMap X.K X.L (e a)) = w169090 X.w692453 :=
    w091057 X.transcendental he
  have hg' : 2 * w236986 X.v911682 X.L + 1 ≤ 8 * g - 8 := by rw [X.w858492]; omega
  obtain ⟨la, la', G₁, w315772, h₁, h₁', w937357, -, hcov⟩ :=
    w648506 (w414592 hg) hg' (w223424 _ c) hc w681963
  obtain ⟨G, hG, w568790⟩ := w189948 h₁
  obtain ⟨G', hG', w474372⟩ := w189948 h₁'
  refine ⟨la, la', G, G', w568790, w474372, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, w416767, w809383] using hcov P
  · rw [w722363]
    exact w937357 P

theorem w889952.w127794 (hg : 2 ≤ g) (h : X.w889952 e la G) {s : X.K} (hs : s ∈ X.w404988 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ w856334 (8 * g - 8) A ∧
      s / w816767 e la 0 * aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) (derivative G) =
        aevalAeval (w125730 (w816767 e la)) (w949413 (w816767 e la)) A := by
  have hc : w788771 _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.v911682).injective
  have hs' : algebraMap X.K X.L s ∈ w169090 (((1 : ℕ) : ℤ) • X.w692453) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, w146431, hqt, hq⟩ :=
    hc.w284285.w165018 hc.w639936 hc.w346957 ((hc.w115947 1 _).1 hs')
  have hp := hc.w284285
  rw [natDegree_map_eq_of_injective hinj, h.v416253 hg, Nat.add_sub_cancel_left] at hqt
  rw [← w416767, ← w809383] at hp hq
  rw [derivative_map, w813183, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, w088162⟩ := hp.w303945 (F := X.F) w146431 hq.symm
  subst hA
  refine ⟨A, ?_, hqt.v074346 (algebraMap X.F X.v911682).injective, w088162.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.v416253 hg] at w146431
  exact w146431

end w194980

end w439130.w250134
