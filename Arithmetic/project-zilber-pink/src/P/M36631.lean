module
public import P.M99757

public section

noncomputable section

namespace w439130.w611278

open Matrix

variable {g : ℕ}

private def v881502 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def w236866 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def w560318 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def v518422 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma w785002 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    w236866 S hS ∈ v881502 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma w617500 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    v518422 U V h ∈ v881502 g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [v518422, inv_eq_right_inv h]

private lemma w649103 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    w560318 S hS ∈ v881502 g := by
  have w513829 : SymplecticGroup.symJ (Fin g) ℤ ∈ v881502 g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : w560318 S hS = SymplecticGroup.symJ (Fin g) ℤ *
      w236866 (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [w560318, w236866, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem w513829 (w785002 _ _)) (inv_mem w513829)

private lemma w048510 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (w236866 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [w236866, fromBlocks_mulVec]

private lemma w900694 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (w560318 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [w560318, fromBlocks_mulVec]

private lemma w650039 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (v518422 U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [v518422, fromBlocks_mulVec]

private def w923933 (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma w923933.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : w923933 F γ) (hδ : w923933 F δ) : w923933 F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma w149172 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma w719511 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma w850176 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← w149172, h] at h2
  rw [w149172, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma w036190 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← w719511, h] at h2
  rw [w719511, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def v661921 (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma v661921.v487987 {v : Fin g ⊕ Fin g → ℤ} (w573381 : v661921 v)
    (γ : symplecticGroup (Fin g) ℤ) : v661921 (γ.1 *ᵥ v) := by
  intro d hd
  apply w573381 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def w788510 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  w236866 (single i i k) (by simp)

private def w710229 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  w560318 (single i i k) (by simp)

private def w301443 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  v518422 (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma w603378 (i : Fin g) (k : ℤ) : w788510 i k ∈ v881502 g :=
  w785002 _ _

private lemma w711642 (i : Fin g) (k : ℤ) : w710229 i k ∈ v881502 g :=
  w649103 _ _

private lemma w122715 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    w301443 i j k hij ∈ v881502 g :=
  w617500 _ _ _

private lemma w269461 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (w788510 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [w788510, w048510]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma w964441 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (w710229 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [w710229, w900694]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma w807233 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (w301443 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [w301443, w650039]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma w303028 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    w923933 F (w788510 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [w269461] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma w687991 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    w923933 F (w710229 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [w964441] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma w233767 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : w923933 F (w301443 i j k hij) := by
  intro l hl
  have w425870 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [w807233] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, w425870, hjl]

private def v668546 (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma w231668 {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    v668546 a' c' < v668546 a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma w041130 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma w893699 (F : Finset (Fin g)) : w923933 F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma w691511 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, v668546 a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      v661921 (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ v881502 g ∧
        w923933 F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ v881502 g →
      w923933 F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → v668546 a' c' < v668546 a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ v881502 g ∧
          w923933 F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm w118301 w495259 hw hs'
    obtain ⟨h, hh, w152601, w527667⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (w495259 ▸ hprim.v487987 m)
    exact ⟨h * m, mul_mem hh hm, w152601.mul w118301, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, w495259, w527667]⟩
  have w899680 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have w065327 : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have w966920 := w899680 i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := w041130 (a i) (c i) hci hle
      exact step (w788510 i k) _ _ (w603378 i k) (w303028 w966920 k)
        (w269461 i k a c) (w231668 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a w966920 (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := w041130 (c i) (a i) hai hlt.le
      exact step (w710229 i k) _ _ (w711642 i k) (w687991 w966920 k)
        (w964441 i k a c) (w231668 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, w065327 i _ c w966920 (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have w966920 := w899680 i (Or.inr hci)
    refine step (w710229 i (-1) * w788510 i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (w711642 i _) (w603378 i _))
      ((w687991 w966920 _).mul (w303028 w966920 _)) ?_
      (w231668 i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a w966920 (fun j hj => (hs j hj).1) j hj,
        w065327 i _ c w966920 (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, w269461, w964441]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ v881502 g ∧ w923933 F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := w041130 (a i) (a j) haj hle
      have w966920 := w899680 i (Or.inl hai)
      have w123259 := w899680 j (Or.inl haj)
      refine step (w301443 i j k hij) (a + Pi.single i (k * a j)) 0
        (w122715 i j k hij) (w233767 w966920 w123259 k hij) ?_
        (w231668 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a w966920 (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [w807233]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have w674725 := w899680 q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, w893699 F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨w301443 q p (-1) hqp * w301443 p q 1 (Ne.symm hqp),
        mul_mem (w122715 _ _ _ _) (w122715 _ _ _ _),
        (w233767 w674725 hp _ _).mul (w233767 hp w674725 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, w807233, w807233]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨w710229 q 1 * w788510 q (-2) * w710229 q 1,
        mul_mem (mul_mem (w711642 _ _) (w603378 _ _)) (w711642 _ _),
        ((w687991 hp _).mul (w303028 hp _)).mul (w687991 hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        w964441, w269461, w964441]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨w301443 q p 1 hqp * w301443 p q (-1) (Ne.symm hqp),
        mul_mem (w122715 _ _ _ _) (w122715 _ _ _ _),
        (w233767 w674725 hp _ _).mul (w233767 hp w674725 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, w807233, w807233]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma w410909 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ v881502 g ∧ w923933 F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with w677583
  have hS : Sᵀ = S := by
    rw [w677583, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with w257869
  have hd : d p = 0 := by simp [w257869, he, hcp]
  have w223204 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, w223204]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [w677583, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨v518422 _ _ hUV * w236866 S hS,
    mul_mem (w617500 _ _ _) (w785002 _ _), ?_, ?_, ?_⟩
  · intro j hj
    have w070888 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [w257869, he, (hs j hj).2, Ne.symm w070888]
    have w334761 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [w677583, he, w070888, Ne.symm w070888, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, w650039]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, w334761,
        w650039]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm w070888, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, w650039]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, w048510, hSc, w650039]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, w257869, hcp, Pi.single_apply]

private lemma w338132 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [w149172, mulVec_single_one]; rfl

private lemma w139345 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [w719511, mulVec_single_one]; rfl

private lemma w132385 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : w923933 F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ v881502 g ∧ w923933 F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with w573381
  have w401429 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, w573381, w338132,
      w850176 γ j (hγ j hj).1, w036190 γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : v661921 (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, w573381]
    refine v661921.v487987 (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := w691511 F p hp _ _ _ rfl w401429 hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← w573381, hv₁]
  have w789391 : w923933 F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have w221939 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, w139345,
      w850176 δ j (w789391 j hj).1, w036190 δ j (w789391 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, w139345, w850176 δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := w410909 F p hp _ _ w221939 hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma w013995 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, w923933 F γ → γ ∈ v881502 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have w591162 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [w338132, w149172] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [w139345, w719511] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [w591162]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, w152601, h₁, h₂⟩ :=
      w132385 _ p (Finset.mem_insert_self p F) γ hγ
    have hF : w923933 F (h * γ) := by
      intro j hj
      by_cases w070888 : j = p
      · subst w070888; exact ⟨h₁, h₂⟩
      · exact (w152601.mul hγ) j (by simp [w070888, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem w090060 : w198501 := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact w013995 Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end w439130.w611278
