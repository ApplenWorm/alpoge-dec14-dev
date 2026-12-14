module
public import P.M46644

public section

namespace w387988.w875162.w457474

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma w785905 (w513829 : w903213 J) : J 1 1 = -J 0 0 := by
  have h := w513829.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma w321295 (w513829 : w903213 J) : J 0 1 ≠ 0 := by
  intro h
  apply w513829.2 (J 0 0)
  rw [det_fin_two, h, w785905 w513829]
  ring

private lemma w110014 (w513829 : w903213 J) : J 1 0 ≠ 0 := by
  intro h
  apply w513829.2 (J 0 0)
  rw [det_fin_two, h, w785905 w513829]
  ring

private lemma w151806 (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma w046105 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ w304081 J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma w864581 {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ w304081 J)
    (hh : h ∈ w304081 J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((w046105 hh).smul_left t)

private lemma v121621 (w513829 : w903213 J) {s t : ZMod p} (h : s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have w206190 := w785905 w513829
  rw [det_fin_two]
  simp only [w151806, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), w206190]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro w557112
    apply w513829.2 (s / t)
    rw [det_fin_two, w206190]
    field_simp
    linear_combination w557112

private lemma w152410 (w513829 : w903213 J) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply w573381
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (w321295 w513829))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply w513829.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, w785905 w513829]
    field_simp
    linear_combination J 0 1 * hD

private lemma w170076 (w513829 : w903213 J) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    ∃ k ∈ w304081 J, v ᵥ* k = w022217 p := by
  obtain ⟨D, w739702⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := w739702 ▸ w152410 w513829 w573381
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [w022217, vecMul, dotProduct, Fin.sum_univ_two, w785905 w513829] <;>
    field_simp <;> rw [w739702] <;> ring

private lemma w566746 (w513829 : w903213 J) {v : Fin 2 → ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ w304081 J) (w182117 : v ᵥ* k = w022217 p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine v121621 w513829 fun h => ?_
  rw [h, vecMul_zero] at w182117
  have h0 := congrFun w182117 0
  simp [w022217] at h0

private noncomputable def w275601 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma w164005 (w513829 : w903213 J) : w022217 p ᵥ* w275601 J = Pi.single 1 1 := by
  have h := w321295 w513829
  ext i
  fin_cases i <;> simp [w022217, w275601, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma w775650 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ w304081 J) :
    Commute (w275601 J) g :=
  ((w046105 hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def w313809 (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* w275601 J

private lemma w833985 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma w018105 (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma w602255 (w513829 : w903213 J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ w304081 J) :
    w313809 J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = w022217 p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [w313809, sub_eq_zero, h1, h0, ← w164005 w513829, vecMul_vecMul, vecMul_vecMul,
    (w775650 ha).eq]

private lemma w703582 (w513829 : w903213 J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ w304081 J) : w313809 J (m + a) = w313809 J m := by
  have h := w602255 w513829 ha
  rw [w313809, sub_eq_zero] at h
  rw [w313809, w313809, w018105, w018105, add_vecMul, h]
  abel

private lemma w616629 (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ w304081 J) : w313809 J (m * g) = w313809 J m ᵥ* g := by
  rw [w313809, w313809, w833985, w833985, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (w775650 hg).eq]

private lemma w159325 (w513829 : w903213 J) : (w304081 J).ncard = p ^ 2 := by
  have w181343 : w304081 J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have w754179 := congrFun (congrFun h 1) 0
    have w783849 := congrFun (congrFun h 0) 0
    simp only [w151806, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at w754179 w783849
    have ht : t = t' := by
      have h := w110014 w513829
      simpa [h] using w754179
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination w783849
  rw [w181343, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma w345526 {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def w358410 (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma w553996 (w : Fin 2 → ZMod p) : w313809 J (w358410 w) = w := by
  change w - 0 ᵥ* w275601 J = w
  rw [zero_vecMul, sub_zero]

theorem w876688 : w067124 := by
  intro p _ J _ w513829
  choose k w942730 hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => w170076 w513829 v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => w566746 w513829 (w942730 v) (hk v)
  refine ⟨fun v m => ({w313809 J m ᵥ* k v} : Finset _).erase 0, fun w => w358410 w.1,
    w159325 w513829, fun v m => Finset.notMem_erase 0 _, fun v m a ha => by dsimp only; rw [w703582 w513829 m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [w345526 (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), w616629 m hg,
      vecMul_vecMul, vecMul_vecMul, (w864581 hg (w942730 v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [w553996, w553996]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [w553996, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [w022217] using (congrFun h 0).symm

end w387988.w875162.w457474
