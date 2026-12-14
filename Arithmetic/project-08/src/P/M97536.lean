module

public import P.M69642
public import P.M50779
public import P.M60539
public import P.M87874
import P.M19127

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w748890
open v746865 v747052.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem v719688 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem v450865 : w837720 ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem v146168 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem v367423 (s t : Matrix κ ι ℤ) : w837720 ℚ (s - t) = w837720 ℚ s - w837720 ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem w295454 (q : ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (q • t) = (q : ℚ) • w837720 ℚ t := by ext; simp

theorem w443614 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    w837720 ℚ (fromCols t t') = fromCols (w837720 ℚ t) (w837720 ℚ t') := Matrix.fromCols_map _ _ _

theorem w582225 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    w837720 ℚ (fromRows t t') = fromRows (w837720 ℚ t) (w837720 ℚ t') := Matrix.fromRows_map _ _ _

theorem w969091 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    w837720 ℚ (fromBlocks t 0 0 t') = fromBlocks (w837720 ℚ t) 0 0 (w837720 ℚ t') := by
  simp [w837720, Matrix.fromBlocks_map]

theorem v889877 : Function.Injective (w837720 ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem w270838 (t : Matrix κ ι ℚ) : 0 < w997575 t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem w841073 (t : Matrix κ ι ℚ) : w837720 ℚ (w394675 t) = (w997575 t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ w997575 t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (w997575 t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, w394675, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem w876982 (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ w837720 ℚ u = (q : ℚ) • t :=
  ⟨w997575 t, w394675 t, by exact_mod_cast (w270838 t).ne', by exact_mod_cast w841073 t⟩

theorem w148852 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ w837720 ℚ u = (q : ℚ) • t ∧ w837720 ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := w876982 t
  obtain ⟨q', u', hq', h'⟩ := w876982 t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [w295454, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [w295454, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : v747052.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem w081855 (h : X ≤ v663963 (t - t') ⊥) {x} (hx : x ∈ X.1) : v089970 M.W t x = v089970 M.W t' x := by
  have := v860310.1 (v205885.1 (h hx))
  rwa [w234840, sub_eq_zero] at this

theorem v094646 (h : X ≤ v663963 (t - t') ⊥) : X.map t = X.map t' :=
  w998530 fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [w081855 h hx]

theorem w349900 (h : X ≤ v663963 (t - t') ⊥) : X ⊓ v663963 t ⊥ = X ⊓ v663963 t' ⊥ :=
  w998530 fun _ => and_congr_right fun hx => v205885.trans (w081855 h hx ▸ v205885.symm)

theorem w495410 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.w530411 X' ⊓ v663963 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ v663963 t' (X.map t) := w998530 fun y => by
  simp only [v501117, v695908, w509559, v205885, v860310, w015096, w237600, v834731, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change v089970 M.W t (-x) + v089970 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem w191426 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.w530411 X' ⊓ v663963 (fromCols t t') ⊥ ⊓ v663963 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ v663963 t ⊥).w530411 ⊥ := w998530 fun x => by
  simp only [v695908, w509559, v205885, v860310, w015096, w237600, v834731, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem w578509 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.w530411 X' ⊓ v663963 (fromBlocks t 0 0 t') ⊥ = (X ⊓ v663963 t ⊥).w530411 (X' ⊓ v663963 t' ⊥) := w998530 fun x => by
  simp only [v695908, w509559, v205885, v860310, w458368, w237600, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : v746865} {S : A.M.Sub ι}

theorem w715016 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : w837720 ℚ u = q • t)
    (S : A.M.Sub ι) : w373349 u S = S.map t := by rw [w373349, h, w583701 hq.isUnit]

theorem v933488 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : w837720 ℚ u = q • t)
    (S : A.M.Sub ι) : v569334 u S = S ⊓ v663963 t ⊥ := by rw [v569334, h, w956577 hq.isUnit]

theorem w325085 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (s * t) S = w373349 s (w373349 t S) := by
  rw [w373349, v146168, ← v747052.Sub.v708928]

theorem w228437 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w373349 t (v569334 (s * t) S) = v569334 s (w373349 t S) := by rw [v569334, v146168, ← v915491, w373349, w394889]

theorem w650706 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : v569334 t (v569334 (s * t) S) = v569334 t S := by
  rw [v569334, v569334, v146168, ← v915491, inf_assoc, ← v584414, inf_bot_eq]

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → A.M.W) : v089970 A.M.W (w223589 ℚ e) x = fun k => x (e.symm k) :=
  w216599 e.symm _ (fun k => by simp [w223589]) (fun k i h => by simp [w223589, ← Equiv.eq_symm_apply, h]) x

theorem w805911 {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [w536719] using hz
  · exact fun h => ⟨_, h, by simp [w536719]⟩

theorem w655294 (x : ι ⊕ κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = fun i => x (.inl i) :=
  w216599 Sum.inl _ (fun k => by simp [w179921]) (fun k i h => by simp [w179921, h]) x

omit [Fintype ι] in
theorem w830084 (x : κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [w830422, w788089]

omit [Fintype ι] [Fintype κ] in
theorem w537788 {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem w394381 (X : A.M.Sub (ι ⊕ κ)) : v569334 (w179921 ι κ) X = w550236 ⊥ (flat X) := w998530 fun x => by
  simp only [v695908, v205885, w509559, v860310, w655294, w830084]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, w537788]

theorem w039631 (X : A.M.Sub κ) : w373349 (w788089 ι κ) X = w550236 ⊥ X := w998530 fun y => by
  simp only [v501117, w509559, v860310, w830084]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, w537788]⟩

theorem w402409 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (v639631 e S).map (t.submatrix f.symm e.symm) = v639631 f (S.map t) := by
  refine Subtype.ext ?_
  simp only [v279948, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [w536719, w041254, Function.comp_def]

theorem w248944 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    v639631 e S ⊓ v663963 (t.submatrix f.symm e.symm) ⊥ = v639631 e (S ⊓ v663963 t ⊥) := w998530 fun x => by
  simp only [v695908, w805911, v205885, v860310, w041254, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => v089970 A.M.W t (fun i => x (e i)) k = 0)

theorem w500783 (e : ι ≃ κ) (S : A.M.Sub ι) : w322504.w553964 (v639631 e S) = w322504.w553964 S := by
  have : S ⊓ v663963 (w223589 ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := v860310.1 (v205885.1 hx.2)
    rw [w536719] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [w322504.w361357 (w223589 ℚ e) S, this, w322504.w629957, add_zero]

variable (d : v622112 A)

theorem w477330 (e : ι ≃ κ) (hS : A.v968609 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (w998530 fun x => (h x).trans w805911.symm)

theorem w769495 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.v968609 S := w791961 ⊥ S ▸ w870049
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (w999643 hS hS)
  rw [w791961 (v639631 _ _) S, d.w530411 S S hS hS] at h
  linarith

theorem w195057 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.v968609 (S j)) →
    d.deg (v361912 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.v968609 (S j)) →
    d.deg (v361912 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine w477330 d ((Equiv.refl ι).prodCongr e) (w929122 fun j => hS (e j)) fun x => ?_
    rw [v089462, v089462]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (w769495 d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.v968609 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.w530411 _ _ (hS none) (w929122 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine w477330 d e (w999643 (hS none) (w929122 hS')) fun x => ?_
    rw [v089462, w509559, v089462, Option.forall]
    rfl

theorem w296861 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) : d.deg (w904492.w264436 U) = ∑ j, d.deg (U j) := by
  rw [← w195057 d ι U h]
  refine w477330 d (Equiv.uniqueProd ι Unit) (w929122 h) fun x => ?_
  rw [w904492.w380618, v089462]
  rfl

theorem w978364 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ w870049) (by
    simpa [w322504.w629957] using d.step ⊥ A.w440099)
  have e : (⊥ : A.M.Sub ι) = w904492.w264436 fun _ => ⊥ := w998530 fun x => by
    simp only [w904492.w380618, v860310, funext_iff, forall_const, Pi.zero_apply]
  rw [e, w296861 d fun _ => w870049, unit, Finset.sum_const_zero]

theorem w379882 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ w515103) (by
    simpa [w322504.w038050, A.mass] using d.step ⊤ A.w558743)
  have e : (⊤ : A.M.Sub ι) = w904492.w264436 fun _ => ⊤ := w998530 fun x => by
    simp only [w904492.w380618, v900321, implies_true]
  rw [e, w296861 d fun _ => w515103, unit, Finset.sum_const_zero]

end w748890
end w357961
