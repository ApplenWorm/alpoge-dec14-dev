module

public import P.M34854
import P.M30734
import P.M94378

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909.Frame

open w357961 w357961.w080701 w883580.Field w920300.v349236.w785909

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D] (L : w673210 S D)

theorem w116963 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : w369767 Z' := by
  choose g hg using w512847.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact w352282.w879404 w512847 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem w309227 {i : ℕ} (hi : i < S.r) (ω : w131897) (c : D) : L.w627666 (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold w673210.w627666
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem w795365 {ω ω' : w131897} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.w627666 j ω = L.w627666 j ω' := by
  funext c
  simp only [w673210.w627666, hV, hA]

theorem w928310 {ω ω' : w131897} (w911548 : L.w110366 ω = L.w110366 ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [w673210.T, w911548]
  | succ j ih => funext c; simp only [w673210.T, ih, w795365 L hV hA j]

theorem w741169 {i : ℕ} {ω ω' : w131897} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.w627666 i ω c : ℤ) : ZMod (S.N i)) = ((L.w627666 i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [w673210.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem w094891 {i : ℕ} (hi : i < S.r) {ω ω' : w131897}
    (h : ∀ c, ((L.w627666 (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.w627666 (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [w309227 L hi, w309227 L hi] at e
  simpa using e

theorem w279697 (ω : w131897) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.w110366 ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [w673210.X, w673210.w627666, w673210.T, w524161]

theorem w963176 (ω : w131897) (c : D) : S.Ω * (L.V ω c).val + (L.w110366 ω c).val < S.N 0 := by
  rw [v776857.w410180]
  have h1 : (L.V ω c).val + 1 ≤ S.w211167 := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.w110366 ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem w474721 {ω ω' : w131897} (h0 : L.X 0 ω = L.X 0 ω') : L.w110366 ω = L.w110366 ω' ∧ L.V ω = L.V ω' := by
  have w976298 : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.w110366 ω c).val = S.Ω * (L.V ω' c).val + (L.w110366 ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [w279697, w279697] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (w963176 L ω c),
      Nat.mod_eq_of_lt (w963176 L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div w976298, Nat.mul_add_div w976298, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem w935635 {ω ω' : w131897} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.w110366 ω = L.w110366 ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨w911548, hV⟩ := w474721 L (hX 0 (Nat.zero_le _))
  have w074880 : ∀ i, i ≤ S.r → L.w627666 i ω = L.w627666 i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [w673210.w627666, hV], funext fun c => by simp [w673210.T, w911548]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [w673210.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have w908940 := w094891 L (by omega : i < S.r) (w741169 L (hX (i + 1) hi) ht')
      rw [w309227 L (by omega), w309227 L (by omega), w908940]
  refine ⟨w911548, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact w094891 L hi (w741169 L (hX (i + 1) (by omega)) (w074880 (i + 1) (by omega)).2)

theorem w536483 (j : ℕ) (hj : j ≤ S.r) :
    w369767 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (w778835 D S.Ω × w778835 D S.w211167 × ((k : Fin S.r) → w778835 D (S.N (k + 1))) ×
      (Fin S.r → w778835 D S.w245590)) = Fintype.card (((i : Fin j) → w778835 D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → w778835 D (S.N (j + i))) × (Fin S.r → w778835 D S.w245590)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have w694113 : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have w033666 := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have w574061 := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at w033666
    rw [e1, e2, w694113, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← w033666, w574061, v776857.w410180,
      mul_pow]
    ring
  refine w116963 L.w405995 (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨w911548, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [w673210.X, w795365 L hV hA, w928310 L w911548 hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [w673210.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have w539582 : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have w800715 : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using w539582 j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [w673210.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact w539582 i hji hi
      · have e := w800715 (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨w911548, hV, hA⟩ := w935635 L hX
    exact ⟨w911548, hV, hA, hU⟩

end w920300.v349236.w785909.Frame
