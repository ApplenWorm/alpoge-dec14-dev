module

public import P.M54022
public import P.M17972

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open w903466

theorem w560912.w880964.w386026 {L : Type*} [w694147 L] {x x' : w560912 L} (h : w560912.w880964 x x') (A : ℝ≥0) :
    dist x' (x'.v311397 A) = dist x (x.v311397 A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [w560912.w387374, w560912.w387374, h.v008408, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  {x x' : ∀ i, w560912 (L i)}

theorem w560912.w307669.w224517 (hx : w560912.w307669 𝒰 x) (h : ∀ i, w560912.w880964 (x i) (x' i)) : w560912.w307669 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).w386026 A).trans_le hi

theorem w560912.w307669.w290054 (hx : w560912.w307669 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    w560912.w307669 𝒰 x' := .v886026 fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace w694147.v821677
variable (U : w694147.v821677 𝒰 L N)
theorem w121616 (hx : w560912.w307669 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.v054060 x = U.v054060 x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.w844922 hx (hx.w290054 h)) h)

theorem w985535 (hx : w560912.w307669 𝒰 x) (h : ∀ i, w560912.w880964 (x i) (x' i)) : w560912.w880964 (U.v054060 x) (U.v054060 x') := by
  rw [w560912.w880964, ← (U.w675445 hx (hx.w224517 h)).2, U.w369019 (y := fun _ => w560912.const 0) (.of_forall h),
    (U.v506958 0).2, w560912.v974325]

theorem w398605 (hx : w560912.w307669 𝒰 x) (hx' : w560912.w307669 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, w560912.w911999 (x i) (x' i) (S i)) : w560912.w911999 (U.v054060 x) (U.v054060 x') (U.cls S) := by
  rw [w560912.w911999, ← (U.w071204 S).2]
  exact tendsto_nhds_unique ((U.w826453 (U.w071204 S).1 hx).add (U.w826453 (U.w071204 S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end w694147.v821677
end Lattice

namespace w322504
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem w540162 {M : w322504.{u} R} (x : M.F) (A : ℝ≥0) : (w860461 ι x).v311397 A = w860461 ι (x.v311397 A) := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w560912.w664324, w518136, apply_ite (v747052.Sub.pow ι), v747052.Sub.w594939, v747052.Sub.w263093]

theorem w838552 {M : w322504.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => v747052.Sub.w671133 (iInf_le U j)) ?_
  rw [v747052.Sub.v795506]
  refine Finset.le_inf fun i _ => ?_
  rw [v693648]
  exact iInf_mono fun j => by rw [v747052.Sub.v795506]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{u} R} {N : w322504.{u} R} {x : ∀ i, (P i).F}
theorem w141372 (hx : w560912.w307669 𝒰 x) : w560912.w307669 𝒰 fun i => w860461 ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [w540162]
  refine (w560912.w219764 _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).v311397 A)]

theorem v821677.w391510 (U : v821677 𝒰 P N) (hx : w560912.w307669 𝒰 x) :
    w860461 ι (U.v054060 x) = (U.w521594 ι).v054060 fun i => w860461 ι (x i) := by
  refine w560912.ext (funext fun a => ?_)
  rw [w518136, w694147.v821677.w269943 _ hx, w694147.v821677.w269943 _ (w141372 hx)]
  simp only [w838552, v821677.w900735, w518136, U.w624431]
end Pow

theorem w976979.w836149 {M N : w322504.{u} R} {d : w976979 M N} {V : M.F} {V' : N.F} (w224517 : w560912.w880964 (d.w392085 V) V')
    (w990904 : ∀ x, w560912.w746031 (d.w392085 V) V' (d.w392085 x)) (w360990 : ∀ x, w530770 (d.w392085 x) (d.w392085 V) = w530770 x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.w392085 x) (d.w392085 y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.w392085 (z ⊞₂ t • V) = d.w392085 z ⊞₂ t • d.w392085 V := fun z => by
    rw [d.w939713, d.w547964]
    rw [d.w547964, w659468, w659468, w360990]
  rw [← (w224517.smul t).w933315 (w224517.w305559 (w990904 x) t) (w224517.w305559 (w990904 y) t), ← box, ← box]
  simpa using d.w178083.dist_le_mul _ _

theorem w250285 {M : w322504.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [w661912 _ x, w661912 _ y]
  exact tendsto_atTop_ciInf (w627611 V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : w322504.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.w392143} (U : v821677 𝒰 (fun i => (C i).w779923) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (w305471 : Tendsto (fun i => dist ((C i).w267956 V) ((C i).w216017 (v i))) 𝒰 (𝓝 0))
include w305471

theorem w566879 : w560912.w307669 𝒰 fun i => (C i).w216017 (v i) :=
  (v821677.w988071 (fun i => (C i).w954380) V).w290054 w305471

theorem w664305 : w560912.w307669 𝒰 fun i => (C i).w216017 fun j => -v i j :=
  (w566879 w305471).w224517 fun i => (C i).w223236 (v i)

theorem v821677.w773048 : (U.w954380 fun i => (C i).w954380).w392085 V = U.v054060 fun i => (C i).w216017 (v i) :=
  (U.w768032 _ V).trans ((U.w521594 Unit).w121616 (v821677.w988071 _ V) w305471)

theorem v821677.w311856 (S : M.Sub ι) : w560912.w911999 (w860461 ι ((U.w954380 fun i => (C i).w954380).w392085 V))
    (w860461 ι (U.v054060 fun i => (C i).w216017 fun j => -v i j)) ((U.w954380 fun i => (C i).w954380).w779923 ι S) := by
  rw [U.w773048 w305471, U.w391510 (w566879 w305471), U.w391510 (w664305 w305471)]
  exact (U.w521594 ι).w398605 (w141372 (w566879 w305471)) (w141372 (w664305 w305471))
    fun i => (C i).w447195 (v i) S

theorem v821677.w102948 (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    w344565 (U.w954380 fun i => (C i).w954380) V (U.v054060 fun i => (C i).w216017 fun j => -v i j) := by
  have w615437 := v821677.w988071 (𝒰 := 𝒰) fun i => (C i).w954380
  have w224517 : w560912.w880964 ((U.w954380 fun i => (C i).w954380).w392085 V) (U.v054060 fun i => (C i).w216017 fun j => -v i j) := by
    rw [U.w773048 w305471]
    exact (U.w521594 Unit).w985535 (w566879 w305471) fun i => (C i).w223236 (v i)
  have w990904 : ∀ x, w560912.w746031 ((U.w954380 fun i => (C i).w954380).w392085 V) (U.v054060 fun i => (C i).w216017 fun j => -v i j)
      ((U.w954380 fun i => (C i).w954380).w392085 x) := fun x a => by
    rw [U.w773048 w305471]
    exact (U.w521594 Unit).w398605 (w566879 w305471) (w664305 w305471)
      fun i => (C i).w187323 (v i) (x.step a)
  have w360990 : ∀ x, w530770 ((U.w954380 fun i => (C i).w954380).w392085 x) ((U.w954380 fun i => (C i).w954380).w392085 V) = w530770 x V :=
    fun x => by
      rw [U.w768032, U.w768032]
      exact tendsto_nhds_unique ((U.w521594 Unit).w826453 (w615437 x) (w615437 V))
        (tendsto_const_nhds.congr fun i => ((C i).w794721 (hC i) x).symm)
  refine ⟨w224517, w990904, w360990, fun x y => ?_⟩
  convert w250285 V x y using 2
  refine le_antisymm (le_ciInf (w976979.w836149 w224517 w990904 w360990 x y)) ?_
  rw [U.w768032, U.w768032]
  exact ge_of_tendsto' ((U.w521594 Unit).w844922 (w615437 x) (w615437 y)) fun i => (C i).w176407 (hC i) x y
end Limit

theorem w930137 (M : w322504.{u} R) (V : M.F) {G : Type} [Group G] (a : w696799 G M)
    (hV : ∀ g, a.w392085 g V = V) : ∃ (C : ℕ → M.w392143) (𝒰 : Ultrafilter ℕ) (N : w322504.{u} R)
      (U : v821677 𝒰 (fun i => (C i).w779923) N) (V' : N.F) (b : w696799 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      w344565 (U.w954380 fun i => (C i).w954380) V V' ∧ (U.w954380 fun i => (C i).w954380).w852154 a b ∧
      (∀ g, b.w392085 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), w560912.w911999 (w860461 ι ((U.w954380 fun i => (C i).w954380).w392085 V)) (w860461 ι V')
        ((U.w954380 fun i => (C i).w954380).w779923 ι S) := by
  choose C v hC lt using fun i : ℕ => w408919 V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have w305471 : Tendsto (fun i => dist ((C i).w267956 V) ((C i).w216017 (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := w544664 (hyperfilter ℕ) (fun i => (C i).w779923) M.v296260 fun i => (C i).w954380.v296260.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).w922136, (a.hom g).w696044, congrArg (·.step t) (hV g)]
  choose b w163620 lift using fun i => (C i).w677320 a (fix i)
  obtain ⟨β, hβ⟩ := U.w528792 b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.w102948 w305471 hC, U.w194911 _ w163620 hβ, fun g => ?_,
    fun ι _ => U.w311856 w305471⟩
  rw [U.w820520 (fun i => (b i).w880008 g) (hβ g Unit) (w664305 w305471)]
  exact congrArg U.v054060 (funext fun i => (C i).w963828 (fix i) (lift i) g _)
end w322504

end w357961
