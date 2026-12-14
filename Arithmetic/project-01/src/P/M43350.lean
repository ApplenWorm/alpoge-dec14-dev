import P.M57609

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 w478944 w207321 w957165 w733344)
open w357961.w560388.w846893 (v973332)

section Chain
variable {K : Type} [Field K] {M : w322504.{0} K} {κ : Type} [DecidableEq κ]

private theorem w045199 (V : Finset κ → M.Sub Unit) (f : κ → M.tov747052.w775052) (c : ℝ)
    (short : ∀ I β, β ∉ I → w553964 (V I ⊓ Sub.w884235 (f β) ⊥) ≤ c)
    (w727026 : ∀ I β, β ∉ I → (V I).v945542 (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      w553964 (V I ⊓ Sub.w884235 (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).v945542 (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.w884235 (1 : M.tov747052.w775052) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.w830938 _).ge.trans ((Sub.w702029 _).l_u_le _))
    simp [bot, w629957, Sub.w830938]
  | β :: l, hl, I, hI => by
    obtain ⟨w061750, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      w045199 V f c short w727026 l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, w061750⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [w193360 (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((w168669 (le_inf ?_ ?_)).trans (short _ β hβ))
        ((w168669 (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.w316784 _ inf_le_left).trans ih₂
      · refine (Sub.w702029 _).le_u ?_
        rw [← Sub.w135733]
        exact (Sub.w702029 _).l_le inf_le_right
    · rw [Sub.w135733, List.toFinset_cons, Finset.union_insert]
      exact (Sub.w316784 _ ih₂).trans (w727026 _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem w962067 (Z : w404550 p dep) (β : v973332 dep) (k : ℕ) (t : v973332 dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.w727026, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem w546481 (Z : w404550 p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (v973332 dep)) (β : v973332 dep) (hβ : β ∉ I) :
    (Z.G.v121055 {t | ∀ β', w614340 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).v945542
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.v121055 {t | ∀ β',
        w614340 p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.w651474 (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.w020777 ?_)
  · rw [w962067, mul_assoc, w962067, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | w713276
    · have e : w614340 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = w614340 p t β' + h := by
        simp only [w614340, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : w614340 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change w614340 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : w614340 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = w614340 p t β' := by
        simp [w614340, Pi.single_eq_of_ne w713276]
      change w614340 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, w713276, false_or]
      exact ht β'
end Shift

theorem w824233 : w939290 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := v394629 (Fintype.card (v973332 dep)) n a e σ
  obtain ⟨v, w573381, w357609, w421000, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ w573381
    have : 0 ≤ w132213 dep n a e := by
      unfold w132213
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.w880542 (B := v973332 dep)
    refine P.w041753.inter ?_
    measurability
  have w749297 : (w733344 (w957165 dep) (σ ^ 2)).real E ≤ w553964 (S.Z.L.lift (S.X.C.cell E)) := by
    have w530496 : E ∩ P.w178482 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have w461796 : E ∩ (P.w178482 \ P.w682062) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : w553964 (S.X.C.cell E) = (w733344 (w957165 dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.w950659 E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [w207321.M, w207321.v436134, ← S.X.C.w391559 _ _ hE P.w352401,
      ← S.X.C.w391559 _ _ hE (P.w352401.diff P.w041753), w530496, w461796,
      S.X.C.w476128, w629957, sub_zero, cell] at len
    linarith
  have w627466 : v ≤ w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine w357609.trans (w749297.trans (w168669 ((S.Z.L.lift_le _ hE).trans (S.Z.G.w020777 ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have w305471 := abs_le.1 (hd β)
    have w686399 := hω β
    constructor <;> linarith
  let V : Finset (v973332 dep) → S.Z.N.Sub Unit := fun I => S.Z.G.v121055 {t | ∀ β',
    w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      w553964 (V I ⊓ Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (w421000 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (w045199 V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => w546481 S.Z.tow404550 _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have w343892 : w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (v973332 dep) * c := by
    have w205863 : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.w020777 fun t ht _ β' => ?_
      simpa using ht β'
    refine (w168669 (inf_le_inf_right _ w205863)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (v973332 dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (v973332 dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (v973332 dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (v973332 dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (v973332 dep) : ℝ) *
      (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (v973332 dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (v973332 dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (v973332 dep) : ℝ) * (1 / σ) = Fintype.card (v973332 dep) / σ := by ring
    have e₂ : (Fintype.card (v973332 dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (v973332 dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (v973332 dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end w439130.w873140
