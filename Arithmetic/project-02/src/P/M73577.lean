import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w232551 (P : w877358 k F) (a : F) : P.v494659 (P.v121985 a) a := Or.inr le_rfl

private theorem w221478 (P : w877358 k F) (m : ℤ) :
    v211053.v957260 (Finsupp.single P m : v211053 k F) = m := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

private theorem w744876 [w030724 k F] (s : Finset (w877358 k F)) (c : w877358 k F → ℤ) :
    v211053.v957260 (∑ P ∈ s, Finsupp.single P (c P) : v211053 k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [v211053.v957260]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, v211053.w763942, w221478, ih]

private theorem w002687 (s : Finset (w877358 k F)) (c : w877358 k F → ℤ) (R : w877358 k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : v211053 k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem w784953 [w030724 k F] (w114902 : w536477) (hI : w312677) (hM : w458836)
    (hC : w620385) (Q : w877358 k F) (S T : Finset (w877358 k F)) (w403273 : Q ∉ S) (w869645 : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : w877358 k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.v494659 N (u - 1)) ∧ (∀ P ∈ T, P.v494659 (c P) u) ∧ ∀ P, P ≠ Q → P.v494659 0 u := by
  set g : ℤ := (w236986 k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have w819175 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set w721935 : v211053 k F := Finsupp.single Q m with w873296
  set w557457 : v211053 k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with w182872
  set w461399 : v211053 k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with w902343
  have w655617 : ∀ R, w721935 R = if R = Q then m else 0 := by
    intro R
    simp [w721935, Finsupp.single_apply, eq_comm]
  have w868476 : ∀ R, w557457 R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    w002687 S (fun _ => (N : ℤ)) R
  have w432260 : ∀ R, w461399 R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    w002687 T (fun P => (c P : ℤ)) R
  have w698275 : ∀ R, 0 ≤ w461399 R := fun R => by rw [w432260]; split_ifs <;> simp
  have w883109 : ∀ R, 0 ≤ w557457 R := fun R => by rw [w868476]; split_ifs <;> simp
  have w926911 : w721935.v957260 = m := w221478 Q m
  have w750049 : w557457.v957260 = K := by
    rw [w182872, w744876, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have w277076 : w461399.v957260 = C := w744876 T _
  have w085608 := w114902 k F w721935 (by rw [w926911]; linarith)
  have f1 := w114902 k F (w721935 - w557457) (by rw [v211053.w670036, w926911, w750049]; linarith)
  have f2 := w114902 k F (w721935 - w461399) (by rw [v211053.w670036, w926911, w277076]; linarith)
  have w207706 := w114902 k F (w721935 - w557457 - w461399) (by rw [v211053.w670036, v211053.w670036, w926911, w750049, w277076]; linarith)
  rw [w926911] at w085608
  rw [v211053.w670036, w926911, w750049] at f1
  rw [v211053.w670036, w926911, w277076] at f2
  rw [v211053.w670036, v211053.w670036, w926911, w750049, w277076] at w207706
  have w035813 : (0 : ℤ) < Module.finrank k (w169090 k w721935) := by rw [w085608]; linarith
  have : FiniteDimensional k (w169090 k w721935) := Module.finite_of_finrank_pos (by exact_mod_cast w035813)
  have w289013 : (0 : ℤ) < Module.finrank k (w169090 k (w721935 - w557457)) := by rw [f1]; linarith
  have : FiniteDimensional k (w169090 k (w721935 - w557457)) := Module.finite_of_finrank_pos (by exact_mod_cast w289013)
  have pf2 : (0 : ℤ) < Module.finrank k (w169090 k (w721935 - w461399)) := by rw [f2]; linarith
  have : FiniteDimensional k (w169090 k (w721935 - w461399)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : w169090 k (w721935 - w557457) ⊓ w169090 k (w721935 - w461399) = w169090 k (w721935 - w557457 - w461399) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (w721935 - w557457 - w461399) R = (w721935 - w557457) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, w432260 R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (w721935 - w557457 - w461399) R = (w721935 - w461399) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, w868476 R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.w826404 ?_ (h3 R), fun R => R.w826404 ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [w698275 R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [w883109 R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (w169090 k (w721935 - w557457)) (w169090 k (w721935 - w461399))
  rw [hinf] at hsum
  have w986170 := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at w986170
  have hle : w169090 k (w721935 - w557457) ⊔ w169090 k (w721935 - w461399) ≤ w169090 k w721935 :=
    sup_le (w916034 hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [w883109 R])
      (w916034 hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [w698275 R])
  have heq : w169090 k (w721935 - w557457) ⊔ w169090 k (w721935 - w461399) = w169090 k w721935 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (w169090 k (w721935 - w557457) ⊔ w169090 k (w721935 - w461399) : Submodule k F) : ℤ) =
        Module.finrank k (w169090 k w721935) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ w169090 k w721935 := by
    refine w916034 hI (fun R => ?_) (by simpa using w990532 (F := F) hI hC (1 : k))
    rw [w655617]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => w403273 (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.w621548 hM (P.w826404 (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, w655617 P, w868476 P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => w869645 (h ▸ hP)
    refine P.w826404 (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, w655617 P, w432260 P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.w826404 ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, w655617 P, hPQ, ite_false]
    linarith [w698275 P]

theorem w512485 : w660009 → w773966 := by
  intro w512847 _ w114902 w712313 hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := w712313 k F S h n
  have hfin : {P : w877358 k F | P.v121985 y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, w877358.v511322]
    · exact w512847 k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have w920028 : ∀ P, P ∈ T ↔ P.v121985 y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.v121985 y).toNat with hN
  obtain ⟨u, w625383, w070823, w565316⟩ := w784953 w114902 hI hM hC Q S T hQ
    (fun w869645 => ((w920028 Q).mp w869645).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((w920028 P).mp hP).2.1) N
    (fun P => (-P.v121985 y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P w572634 hPQ => ?_⟩
  · have w003307 : n P - P.v121985 y ≤ N := by
      have h1 : (n P - P.v121985 y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.v121985 y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.v121985 y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.w826404 (by omega) (P.w058150 hM (w232551 P y) (w625383 P hP)))
  · by_cases w883883 : P.v121985 y < 0
    · have w790002 : P ∈ T := (w920028 P).mpr ⟨w883883.ne, w572634, hPQ⟩
      have hc : ((-P.v121985 y).toNat : ℤ) = -P.v121985 y := Int.toNat_of_nonneg (by omega)
      have := P.w058150 hM (w232551 P y) (w070823 P w790002)
      exact P.w826404 (by simp only [hc]; omega) this
    · have := P.w058150 hM (Or.inr (not_lt.mp w883883) : P.v494659 0 y) (w565316 P hPQ)
      simpa using this

end w439130.w902588
