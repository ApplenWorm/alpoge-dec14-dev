import P.M57400
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace w901613.w546555
open MvPolynomial hiding funext
open IntermediateField E291425
open w955610 (v343061 v159054 w241103 w723886)
open w901613.w885523 (Lift w703009 w746031 opt w884758)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure w526792 (f : v838904 κ 2) (Y : Set (w248617 → κ)) : Type where
  A : w704041 κ 2
  B : w704041 κ 2
  z : w248617 → κ
  w191004 : w440473 f A
  pB : w440473 f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  n746359 : eval (z ∘ .inl) A ≠ 0
  w523663 : eval (z ∘ .inl) B ≠ 0
namespace w526792
variable {f : v838904 κ 2} {Y : Set (w248617 → κ)}
def a (t : w526792 f Y) : w704041 κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : w526792 f Y) : w704041 κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : v838904 κ 2) (Y : Set (w248617 → κ)) (x : Fin 3 → Ω) (t : w526792 f Y) : Ω := aeval x t.a / aeval x t.b
theorem v604374 (t : w526792 f Y) : t.a ≠ 0 := mul_ne_zero t.w191004.1.1 (C_ne_zero.2 t.w523663)
theorem w085426 (t : w526792 f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.w191004.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.n746359)⟩
theorem ex (w283685 : w007618 Y) {A B : w704041 κ 2} (p : w440473 f A) (q : w440473 f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : w526792 f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, w617143, w020316⟩ := w283685 _ (p.1.mul q.1)
  rw [map_mul] at w020316
  exact ⟨⟨A, B, z, p, q, e, w617143, left_ne_zero_of_mul w020316, right_ne_zero_of_mul w020316⟩, rfl, rfl⟩
theorem w990904 [IsAlgClosed κ] (w073250 : w811773) (w283685 : w007618 Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : w746031 κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex w283685 (w660192 w073250 t.w191004) (w660192 w073250 t.pB) (by
    rw [(f.w047498 t.w191004.1).2, (f.w047498 t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.n746359
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.w523663
  have w624511 := (map_ne_zero (algebraMap κ Ω)).2 t.n746359
  have w886459 : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have w407511 : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have w215507 : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, w407511, w215507]
  field_simp
theorem v777704 (hx : AlgebraicIndependent κ x) (many : w329431 f) (w283685 : w007618 Y) : ∃ s : Fin 3 → w526792 f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := w713004 many
  have w857491 : ∀ i n, w440473 f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := w042895.w647353 ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex w283685 (w857491 (i.1 + 1) (E 0).totalDegree).1 (w857491 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(w857491 _ _).2, (w857491 _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := w470890 hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).v604374, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).w523663.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).n746359.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem w715738 (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (w283685 : w007618 Y) (tt : w355979 f kt Y) : w703009 kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, w560602, w531508⟩ := w986493 hx a b _ w085426 P
  obtain ⟨N', D', n', w747348, w583709, w462446, w810668, w623347⟩ := w986493 hx a b _ w085426 Q
  replace w560602 : aeval (v f Y x) P * aeval x D = aeval x N := w560602
  replace w810668 : aeval (v f Y x) Q * aeval x D' = aeval x N' := w810668
  obtain rfl : N = 0 := hx (by rw [← w560602, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 w462446
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [w810668, z, map_zero])
  obtain ⟨z, w617143, w020316⟩ := w283685 _ (w042895.w647353 ((a2.mul w583709).mul w747348) (mul_ne_zero (mul_ne_zero a3 w462446) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at w020316
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((w531508 _ w020316.1.1).trans (map_zero _))).resolve_right w020316.1.1,
    left_ne_zero_of_mul ((w623347 _ w020316.1.2).trans_ne w020316.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.w191004 t.pB t.deg z w617143 _ t.mem
end w526792

theorem w447643 : w627638 := fun w073250 log w236196 κ _ _ _ f d2 kt Y hc many w283685 tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := w872490 κ
  obtain ⟨φ, -, hφ⟩ := w073250.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have w079641 := l1
    rw [show (f.pow 1).F = f.F from funext fun i => v838904.w264874 _] at w079641
    exact w079641
  obtain ⟨W, w850106, w392929, w579066⟩ := w925266 (κ := κ) (hx.ne_zero 0)
  have w374330 := w526792.w990904 w073250 w283685 l
  obtain ⟨s, ind⟩ := w526792.v777704 hx many w283685
  have pt := w526792.w715738 hx w283685 tt
  have v0 : ∀ t, w526792.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.v604374) ((map_ne_zero_iff _ hx).2 t.w085426.2.2)
  have w187560 : adjoin κ (Set.range (w526792.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact w579066 _ _ _ t.w085426.1 t.w085426.2.1)
  generalize w526792.v f Y x = v at w374330 ind pt v0 w187560
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → w050903 f := fun u u1 w780697 w991243 =>
    w236196 κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, w850106 (w187560 u1)⟩ : adjoin κ (v343061 x)), w780697, w991243⟩ (w850106 (w187560 u1))
  by_cases c : ∀ r ∈ v343061 x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.w721993⟩ l c pt w374330
      ((trdeg_le_of_injective (inclusion w187560) (inclusion_injective w187560)).trans w392929) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, w780697, w991243, _⟩ => fin u u1 w780697 w991243
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have w780697 : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := w374330 (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have w991243 : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := w884758 (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 w780697 w991243
  refine .inr (fin _ u1 w991243 (by_contra fun n => ?_))
  have w399631 : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 w991243) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [w780697, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using w579066 _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine w997126 W w392929 _ (by simp) ?_ (opt (a := x i / x j) w399631 fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, w187560 w780697, w187560 u1]

end
end w901613.w546555
