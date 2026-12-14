module

public import P.M12838
public import P.M06321
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w621536

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K)

theorem w738985 (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem w860527 (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [w187995.w799262, mul_comm (𝓑.dual a), 𝓑.w075722]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem w392785 (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← w260052.w224328 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, w860527]

theorem w080761 (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [w738985 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem w809707 : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← w260052.w224328 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← w260052.w224328 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, w080761, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => w860527 𝓑 l l j

end Dual

section w745122

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def v248192 (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def w438611 (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem v259204 (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem w952185 (a b : Fin (𝓑.m + 1) → L[X]) : v248192 𝓑 φ (a + b) = v248192 𝓑 φ a + v248192 𝓑 φ b := by
  simp [v248192, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem w999788 (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    v248192 𝓑 φ (fun l => C c * a l) = algebraMap L A c * v248192 𝓑 φ a := by
  simp [v248192, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem w092956 (q : L[X]) :
    v248192 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [v248192, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.w692732]

omit [Algebra k L] [IsScalarTower k L A] in
theorem w352870 (c : L) :
    v248192 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [w092956, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem w004155 (a b : Fin (𝓑.m + 1) → L[X]) : v248192 𝓑 φ (a - b) = v248192 𝓑 φ a - v248192 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← w952185, sub_add_cancel]

theorem w314262 (a b : Fin (𝓑.m + 1) → L[X]) :
    v248192 𝓑 φ a * v248192 𝓑 φ b = v248192 𝓑 φ (w438611 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : v248192 𝓑 φ (w438611 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [v248192, w438611, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, v248192, v248192, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end w745122

section w806029

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

omit [DecidableEq ι] in
theorem w816739 (𝓑 : v354052 k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (w260052.w231233 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem w222387 {a : Fin (𝓑.m + 1) → P.L[X]} (h : v248192 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((w816739 𝓑 N).comp e e.injective)
  have w382661 : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : v248192 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, v248192]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 w382661 (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem w462493 {a b : Fin (𝓑.m + 1) → P.L[X]} (h : v248192 𝓑 Y.y a = v248192 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (w222387 Y (by rw [w004155, h, sub_self]))

theorem w765690 {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (w222387 Y (by rw [w092956]; exact h)) 0
  simp at this
  exact hq this

def w708171 : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, v248192 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨w438611 𝓑 a b, (w314262 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, w952185 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, w352870 𝓑 Y.y c⟩

theorem w952315 {f : Y.E} : f ∈ w708171 Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], v248192 𝓑 Y.y a = f := Iff.rfl

def v812463 (f : w708171 Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem w550489 (f : w708171 Y) : v248192 𝓑 Y.y (v812463 Y f) = f := Classical.choose_spec f.2

theorem w053504 {f : w708171 Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : v248192 𝓑 Y.y a = f) : v812463 Y f = a :=
  w462493 Y ((w550489 Y f).trans h.symm)

theorem w713358 (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ w708171 Y := ⟨_, w092956 𝓑 Y.y q⟩

theorem w168279 (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ w708171 Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [v248192, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end w806029

end w621536
end w387988.w897473
