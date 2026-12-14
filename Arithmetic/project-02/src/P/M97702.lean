module
public import P.M81117

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414
variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t}

def w131038 (r t : ℕ) (c : Fin (w364015 r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem w923254 (c : Fin (w364015 r t + 1)) :
    w131038 r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [w131038]

namespace v601116
variable (D : E.v601116) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (w364015 r t + 1)) k}

def w588642 {R : Type} [CommRing R] [Algebra k R] (P : E.w300491 R) (c : Fin (w364015 r t + 1))
    (y : Fin (w364015 r t + 1) → R) : Prop :=
  (w131038 r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.w588642 (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.w400288 h⟩ + E.w208618 (.ofMul u) ∧ y = D.v812463 (index r t c).1 x u

private theorem w907339 {R : Type} [CommRing R] [Algebra k R] {P : E.w300491 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.w588642 (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.w400288 h⟩ + E.w208618 (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.w400288 h⟩) = 0 := by
    rw [map_sub, T.ext (D.w807773 b R ⟨x, T.w400288 h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem w443130 {R : Type} [CommRing R] [Algebra k R] {P : E.w300491 R} {c : Fin (w364015 r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : w131038 r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.w588642 (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.w400288 h⟩ + E.w208618 (.ofMul u)) :
    D.w588642 P c (D.v812463 b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem w235597 {R : Type} [CommRing R] [Algebra k R] {Q : T.w300491 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.w588642 Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.v812463 b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [v812463, Equiv.apply_symm_apply, w723857, mul_one, D.w034093 b R Q x h]

private theorem w825000 {R : Type} [CommRing R] [Algebra k R] {Q : T.w300491 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.w588642 Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.v812463 b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [v812463, Equiv.apply_symm_apply, D.w034093 b R Q x h, (T.w400288 h).1, w989286, one_mul]

private theorem w469128 {R : Type} [CommRing R] [Algebra k R] {Q : T.w300491 R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.w588642 Q b x) (hx' : T.w588642 Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.w400288 hx⟩ + E.w208618 (.ofMul u) = D.sec b' R ⟨x', T.w400288 hx'⟩ + E.w208618 (.ofMul u')) :
    D.v812463 b x u = x b' ^ (D.N + 1) • D.v812463 b' x' u' := by
  have hd : D.sec b R ⟨x, T.w400288 hx⟩ - D.sec b' R ⟨x', T.w400288 hx'⟩ = E.w208618 (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.w928753 hx hx'
  funext c
  have hp : w989286 u' (index r t c).2.2 = w989286 (u' / u) (index r t c).2.2 * w989286 u (index r t c).2.2 := by
    rw [← w445042, div_mul_cancel]
  simp only [v812463, Pi.smul_apply, smul_eq_mul]
  rw [D.w056556 b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.w449565 j) (hV : D.w712523 ρ') (hC : D.v468098 ρ')
include hT hV hC

theorem w420459 {R : Type} [CommRing R] [Algebra k R] {P : E.w300491 R} {j x} (h : D.w588642 P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.w400288 h0).1 (T.w400288 h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.w235597 h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.w400288 h0).1]
  · exact Subsingleton.elim _ _

theorem w386486 {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.w300491 R} {j x} (h : D.w588642 P j x) :
    w131038 r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem w223907 {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (w364015 r t + 1) → R}
    (hj : w131038 r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.w300491 R, D.w588642 P j x := by
  obtain ⟨b, rfl⟩ := (w923254 j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have w114966 : T.w588642 (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.w208618 (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.w208618 (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.w807773 b R _
  exact ⟨_, D.w443130 (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) w114966 rfl⟩

theorem w666783 {R : Type} [CommRing R] [Algebra k R] {P Q : E.w300491 R} {j x} (hP : D.w588642 P j x) (hQ : D.w588642 Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.w235597 h0 u, D.w235597 h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.w825000 h0 u, D.w825000 h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem w219886 {R : Type} [CommRing R] [Algebra k R] {P : E.w300491 R} {i j x y} (hx : D.w588642 P j x)
    (hy : D.w588642 P i y) : x = x i • y := by
  have hy1 := (D.w420459 hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.w469128 h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem w421868 {R : Type} [CommRing R] [Algebra k R] {P : E.w300491 R} {i j x} {u : R} (hi : w131038 r t i)
    (hx : D.w588642 P j x) (hu : u * x i = 1) : D.w588642 P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (w923254 i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.v812463 (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [v812463, hib, D.w678778, w723857, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨w247127, hP1⟩ := D.w907339 h1
  rw [D.w469128 h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.w443130 (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem w204318 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.w300491 R}
    {j x} (h : D.w588642 P j x) : D.w588642 (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.w588642 (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.w787525 f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.w400288 h1⟩ +
      E.w208618 (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.w365817, D.w807209 _ R S f _ ⟨_, T.w400288 h1⟩ fun l => rfl]
  have hc' : w131038 r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, w989286 (fun m => Units.map (f : R →* S) (u m)) ε = f (w989286 u ε) :=
    w594591 (f : R →+* S) u
  convert D.w443130 hc' rfl h1 hP1 using 1
  funext c
  simp only [v812463, map_mul, hu]
  rw [comp_aeval_apply]

theorem w410561 {L : Type} [Field L] [Algebra k L] (P : E.w300491 L) : ∃ j x, D.w588642 P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.w907339 h0
  exact ⟨_, _, D.w443130 (Or.inl ((w923254 _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem w523377 {R : Type} [CommRing R] [Algebra k R] (P : E.w300491 R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.w588642 (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : w131038 r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.w907339 h0
      exact ⟨_, D.w443130 (Or.inl hj) rfl h0 hP⟩
  · refine ⟨⊥, fun S _ _ f => ?_⟩
    rw [Ideal.map_bot]
    constructor
    · rintro ⟨y, hc, -⟩
      haveI := hc.resolve_left hj
      exact (Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _)
    · intro htop
      haveI : Subsingleton S := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm
      obtain ⟨I, hI⟩ := T.isOpen (E.proj (E.map f P)) (index r t j).1
      obtain ⟨x0, h0⟩ := (hI S (AlgHom.id k S)).2
        ((Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _))
      rw [T.map_id] at h0
      obtain ⟨u, hP⟩ := D.w907339 h0
      exact ⟨_, D.w443130 (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.w449565 j) (hV : D.w712523 ρ') (hC : D.v468098 ρ') : w424533 ρ' where
  w300491 := E.w300491
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  w449565 := w131038 r t
  w588642 := D.w588642
  w400288 := D.w420459 hT hV hC
  w400542 := D.w386486 hT hV hC
  w360555 := D.w223907 hT hV hC
  ext := D.w666783 hT hV hC
  w928753 := D.w219886 hT hV hC
  smul := D.w421868 hT hV hC
  w787525 := D.w204318 hT hV hC
  cover := D.w410561 hT hV hC
  isOpen := D.w523377 hT hV hC

end v601116
end w436414
end w387988.w430892
