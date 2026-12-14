module

public import P.M17972
import P.M67763
import P.M81617

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R]
open w903466

theorem w116094 {M : w322504.{u} R} {V x y : M.F} (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := by
  exact w867172 (by simp only [w126598, e, mul_add])

private theorem w203938 {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)]
    {N : Type u} [w694147 N] (U : w694147.v821677 𝒰 L N) {x x' : ∀ i, w560912 (L i)} (hx : w560912.w307669 𝒰 x)
    (hx' : w560912.w307669 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), w560912.w880964 (x i) (x' i)) :
    w560912.w880964 (U.v054060 x) (U.v054060 x') := by
  classical
  let y : ∀ i, w560912 (L i) := fun i => if w560912.w880964 (x i) (x' i) then x i else 0
  let y' : ∀ i, w560912 (L i) := fun i => if w560912.w880964 (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y, hi])
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y', hi])
  rw [U.w121616 hx t, U.w121616 hx' t']
  refine U.w985535 (hx.w290054 t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, w903466.w360789 0]

theorem w733367 (M : w322504.{u} R) (V : M.F) {G : Type} [Group G] (a : w696799 G M)
    (hV : ∀ g, a.w392085 g V = V) : ∃ (C : ℕ → M.w392143) (𝒰 : Ultrafilter ℕ) (N : w322504.{u} R)
      (U : v821677 𝒰 (fun i => (C i).w779923) N) (V' : N.F) (b : w696799 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      w344565 (U.w954380 fun i => (C i).w954380) V V' ∧ (U.w954380 fun i => (C i).w954380).w852154 a b ∧
      (∀ g, b.w392085 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        w560912.w911999 (w860461 ι ((U.w954380 fun i => (C i).w954380).w392085 V)) (w860461 ι V')
        ((U.w954380 fun i => (C i).w954380).w779923 ι S) :=
  w930137 M V a hV

theorem v821677.w049863 {M N : w322504.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{u} R}
    (U : v821677 𝒰 P N) (d : ∀ i, w976979 M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), w560912.w880964 ((d i).w392085 n) ((d i).w392085 n')) :
    w560912.w880964 ((U.w954380 d).w392085 n) ((U.w954380 d).w392085 n') := by
  rw [U.w768032, U.w768032]
  exact w203938 (U.w521594 Unit) (v821677.w988071 (𝒰 := 𝒰) d n)
    (v821677.w988071 (𝒰 := 𝒰) d n') h

theorem w066405 (M : w322504.{u} R) (V : M.F) {G : Type} [Group G] (a : w696799 G M)
    (hV : ∀ g, a.w392085 g V = V) : ∃ (N : w322504.{u} R) (d : w976979 M N) (V' : N.F) (b : w696799 G N),
      w344565 d V V' ∧ d.w852154 a b ∧ (∀ g, b.w392085 g V' = V') ∧
      (∀ n n' : M.F, w560912.w880964 n n' → w560912.w746031 n n' V → w560912.w880964 (d.w392085 n) (d.w392085 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), w560912.w911999 (w860461 ι (d.w392085 V)) (w860461 ι V') (d.w779923 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := w733367 M V a hV
  refine ⟨N, U.w954380 fun i => (C i).w954380, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.w049863 _ (Filter.Eventually.of_forall fun i => ?_)
  rw [w392143.w768032, w392143.w768032]
  refine (C i).w578390 hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.w426676.2.1, hn.w426676.1, hn' t]

def w696799.triv (G : Type) [Group G] (M : w322504.{u} R) : w696799 G M :=
  ⟨⟨fun _ => v747052.Hom.v011996 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem w528901 (M : w322504.{u} R) (V : M.F) :
    ∃ (N : w322504.{u} R) (d : w976979 M N) (V' : N.F), w344565 d V V' := by
  obtain ⟨N, d, V', -, h, -⟩ := w066405 M V (w696799.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

namespace w344565
variable {M N : w322504.{u} R} {d : w976979 M N} {V : M.F} {V' : N.F} (h : w344565 d V V')
include h

theorem w371982 (x : M.F) (t : ℝ≥0) : d.w392085 (x ⊞₂ t • V) = d.w392085 x ⊞₂ t • d.w392085 V := by
  have hs : w530770 (d.w392085 x) (d.w392085 (t • V)) = w530770 x (t • V) := by
    rw [d.w547964, w659468, w659468, h.w360990]
  rw [d.w939713 hs, d.w547964]

theorem w675766 (x y : M.F) :
    dist (d.w392085 x) (d.w392085 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (w250285 V x y)

theorem w609940 {x y : M.F} (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) :
    dist (d.w392085 x) (d.w392085 y) = dist x y := by
  rw [h.w675766]
  simp only [w116094 e, ciInf_const]
end w344565

theorem w392143.w609940 {M : w322504.{u} R} (C : M.w392143) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
    (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) :
    w530770 (C.w267956 x) (C.w267956 y) = w530770 x y := by
  have h1 := C.w176407 hC x y
  simp only [w116094 e, ciInf_const] at h1
  have h2 := C.w954380.w178083.dist_le_mul x y
  have n1 := C.w954380.w785356 x
  have w570428 := C.w954380.w785356 y
  simp only [w392143.w768032, NNReal.coe_one, one_mul] at h2 n1 w570428
  simp only [w530770, n1, w570428, le_antisymm h2 h1]
end w322504

end w357961
