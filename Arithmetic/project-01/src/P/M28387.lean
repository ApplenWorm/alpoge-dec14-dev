module
public import P.M95279
public import P.M67652
public import Mathlib.Data.Fintype.Option
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

private theorem w733885 {σ : Type} (p : MvPolynomial σ ℤ) : (w110843 ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem w740820 {g M : ℕ} {η : Type} [DecidablePred (w908040 (g := g) (M := M))]
    (n : (w935068 g 2 → w935068 g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → w908040 σ) :
    w110843 ℚ (w875034 (η := η) n) =
      ∑ i : {σ : w935068 g 2 → w935068 g M // w908040 σ},
        n i.1 • w110843 ℚ (w440527 (η := η) i.1) := by
  have w220495 : ∀ σ, w110843 ℚ (C (n σ) * w440527 (η := η) σ) = n σ • w110843 ℚ (w440527 (η := η) σ) := by
    intro σ
    rw [map_mul, w110843, map_C, zsmul_eq_mul]
    congr 1
  rw [w875034, map_sum]
  simp_rw [w220495]
  rw [← Fintype.sum_subtype_add_sum_subtype (w908040 (g := g) (M := M))]
  have w579418 : ∑ i : {σ : w935068 g 2 → w935068 g M // ¬ w908040 σ},
      n i.1 • w110843 ℚ (w440527 (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [w579418, add_zero]

theorem w258928 : w215089 := by
  classical
  intro G G' hL hT g M s P hg hP
  have w864562 : w767388 G := hL.1
  obtain ⟨σ₀, n₂, w286148⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.w352749 hT
  have w477261 : ∀ F ∈ P.v714870, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.v714870 := fun j => (hf j).1
  obtain ⟨w645331, hn₂, h₀, -, hreg⟩ := (w926003 f hfP w477261 σ₀ n₂).1 w286148
  have hidx : card P.v185394 ≤ s := by
    obtain ⟨τ, _, y, hy, w887369⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) w887369.2.1
  let ν := {σ : w935068 g 2 → w935068 g M // w908040 σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (w334220 w864562 (hP.level))
  have h4 : 4 ^ g ≤ G s := w142693 w864562 (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := w864562.w016201 2 s
  have w344415 : G s + 1 ≤ G^[2] s := by
    have := w864562.w188650 (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.v185394 + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.v185394 + (G s + 1) ≤ G^[3] s := w864562.v707039 (hidx.trans hs1) w344415
    have w977972 : card ν ≤ G^[3] s := w864562.up hν (by norm_num)
    exact w864562.v707039 h3 w977972
  have w391614 : G s ≤ G^[4] s := w864562.up (x := G s) (i := 1) (by simp) (by norm_num)
  let w268104 : Option (Fin (G s)) → MvPolynomial P.v185394 ℚ := fun o =>
    o.elim (w110843 ℚ (w440527 (η := P.η) σ₀)) fun j => w110843 ℚ (f j)
  let h : ν → MvPolynomial P.v185394 ℚ := fun i => w110843 ℚ (w440527 (η := P.η) i.1)
  have w547617 : ∀ o, (w268104 o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (w733885 _).trans ((w184316 σ₀).trans (h4.trans w391614))
    · exact (w733885 _).trans (((hf j).2.1).trans w391614)
  have w768426 : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (w733885 _).trans ((w184316 i.1).trans (h4.trans w391614))
  have w537471 : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range w268104) → x ∈ Ideal.span (Set.range w268104) := by
    intro x hx
    rw [← w740820 n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', w669754, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.v185394 (Option (Fin (G s))) ν w268104 h
    (fun i => n₂ i.1) hsum w547617 w768426 w537471
  let n₃ : (w935068 g 2 → w935068 g M) → ℤ := fun σ =>
    if hσ : w908040 σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → w908040 σ := fun σ w713276 => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at w713276
    exact w713276 rfl
  have w937917 : w110843 ℚ (w875034 (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [w740820 n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have w804378 : ∀ x, w110843 ℚ (w875034 (η := P.η) n₃) * x ∈ w157457 P f σ₀ → x ∈ w157457 P f σ₀ := by
    intro x hx
    rw [w937917] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (w926003 f hfP w477261 σ₀ n₃).2 ⟨w645331, hn₃, h₀,
    w601944 f hfP w477261 σ₀ n₃ w804378, w804378⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : w908040 σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact w669754 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end w439130.w611278.w808686
