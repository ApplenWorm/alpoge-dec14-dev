module

public import P.M70871
public import P.M10566
public import P.M90876

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w435966

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w790426

open w920300.v493898.w435966.w890708

def v769418 (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem w233953 (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (v769418 q₁ m a t).val = a.val + q₁ * t.val := by
  unfold v769418
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def w761162 (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := v769418 q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [w233953]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [w233953, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def w589286 (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => v769418 q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((w761162 q₁ m).symm (z j)).1, fun j => ((w761162 q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((w761162 q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((w761162 q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (w761162 q₁ m).apply_symm_apply (z j)

theorem w384726 {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    w920300.v493898.w432545 q₁ m (fun j => v769418 q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [w920300.v493898.w432545, w233953]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def w817708 {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem w765612 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → w131897 → w778835 D q₁) (T : w131897 → Fin (r + 1) × ν → w778835 D m)
    (hU : w369767 (v908891 (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → w131897 → w778835 D (q₁ * m))
      (c : (Fin (r + 1) × ν → w778835 D m) → Fin (r + 1) × ν → 𝓞 L),
      w369767 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      v780494 (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w136914 b (Z (x.2, l) o) ≠
          w136914 b (X x o) + (q₁ : 𝓞 L) * w136914 b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * w904693 b ϖ ^ r / m := by
  classical
  let g := w108567 b ϖ r ν
  let g' := w108567 b (-ϖ) r ν
  have hgg : g * g' = 1 := w366768 b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := w366768 b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : w131897 → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => v769418 q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : w369767 Y := by
    have := w357961.w080701.w063112.w523873 hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (w589286 _ q₁ m))
    exact this
  let w719592 : w131897 → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have w013873 : w369767 w719592 := w357961.w080701.w063112.w523873 hY (w817708 (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → w131897 → w778835 D (q₁ * m) := fun y o e => w719592 o ((y.2, y.1), e)
  have w512847 : w369767 (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := w357961.w080701.w063112.w523873 w013873
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ w904693 b ϖ ^ r := fun j => by
    have := w829837 b (-ϖ) r ν j
    rwa [w899920] at this
  obtain ⟨w130284, hct⟩ := w920300.v493898.w326876 q₁ m g' hunit (w904693 b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → w778835 D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (w130284 fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, w512847, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro w926297
  obtain ⟨x, hx⟩ := ho
  apply hx
  have w539582 : w920300.v493898.w432545 q₁ m (Y o) = fun j => T o j.1 j.2 := w384726 q₁ m _ _
  rw [w539582] at w926297
  have hlift := w920300.v493898.w779722 (q₁ * m) g' (Y o)
  have w619250 : g.mulVec (w920300.v493898.w864679 (w719592 o)) =
      w920300.v493898.w864679 (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (w130284 fun j => T o j.1 j.2) := by
    change g.mulVec (w920300.v493898.w864679 ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, w926297]
  have hsum := w823799 b ϖ r ν (w920300.v493898.w864679 (w719592 o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      w136914 b (Z (x.2, l) o) = ∑ d, (g.mulVec (w920300.v493898.w864679 (w719592 o))) (x, d) • b d := hsum.symm
  rw [hL, w619250]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, w920300.v493898.w864679, Y, w233953]
  congr 1
  · simp only [w883580.Field.w136914, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem w969732 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ w904693 b ϖ := by
  unfold w904693
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|w040556 b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end w790426

theorem w911203 (w₀ : w178017 L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : w178017 L, w.tov166225 = w₀.tov166225 →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → w131897 → w778835 w.D q₁) (T : w131897 → Fin (r + 1) × ν → w778835 w.D m),
      w369767 (v908891 (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → w131897 → w778835 w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → w778835 w.D m) → Fin (r + 1) × ν → 𝓞 L),
        w369767 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        v780494 (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.w623945 1 (Z (x.2, l)) o ≠
            w.w623945 1 (X x) o + (q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨w890708.w904693 (w₀.v072991 1) ϖ, w790426.w969732 _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : w890708.w904693 (w.v072991 1) ϖ = w890708.w904693 (w₀.v072991 1) ϖ :=
    congrArg (fun h : w883580.Field.v166225 L => w890708.w904693 (h.v072991 1) ϖ) hw
  rw [← hC]
  exact w790426.w765612 (w.v072991 1) ϖ X T hU

end w920300.v493898.w435966
