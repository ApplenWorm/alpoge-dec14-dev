import P.M67007

noncomputable section

namespace w439130.w824234.w871674

open MvPolynomial V.w052580

abbrev v997034 : Type := (ℕ × v107705 × List v107705 × List v107705) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def w289150 (a : v997034) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem w682138 (hDL : w717639) (w762939 : w032250) : v750849 w289150 := by
  have hb : ComputablePred fun p : (v997034 × v107705) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    w801150 Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have w592256 : v425721 fun (p : (v997034 × v107705) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    w087431 (w762939.ite hb (w762939.var Computable.snd) (w762939.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have w573381 : v425721 fun (q : v997034 × v107705) x => q.2.val (trunc q.1.1.1 x) :=
    w087431 (w762939.val (c := Prod.snd) Computable.snd w592256) fun q x => rfl
  have h0 := w762939.eq w573381 (w762939.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : v750849 fun (a : v997034) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    w650567 (hDL.all h0.1 (l := fun a : v997034 => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : v750849 fun (a : v997034) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    w650567 (hDL.any h0.2 (l := fun a : v997034 => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : v750849 fun (a : v997034) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    w650567 (w762939.eq (w762939.val (c := fun a : v997034 => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (w762939.var (f := fun _ : v997034 × ℕ => 0) (Computable.const 0)))
      (w762939.int (f := fun _ : v997034 => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : v750849 fun (a : v997034) x => x (a.2 + 1) = 1 :=
    w650567 (w762939.eq (w762939.var (f := fun a : v997034 => a.2 + 1) (Computable.succ.comp Computable.snd))
      (w762939.int (f := fun _ : v997034 => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact w650567 (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : v107705} {G H : List v107705} {θ : ℂ}

theorem w343182 {x : ℕ → ℂ} : trunc N x = v749107 (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [w209816, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def v185148 (θ : ℂ) (N : ℕ) (c : v107705) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (v749107 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem w850307 (c : v107705) (z : Fin N → ℂ) : aeval z (v185148 θ N c) = c.val (v749107 θ z) := by
  have h := w820787 (aeval z).toRingHom (v749107 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ v749107 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = v749107 θ z := by
    funext i
    rw [Function.comp_apply, v780369 _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [v185148, ← e, ← h]
  rfl

theorem w772498 (c : v107705) (z : Fin N → ℂ) : c.val (v749107 θ z) =
    ∑ a ∈ Finset.range ((v185148 θ N c).totalDegree + 1), aeval z (homogeneousComponent a (v185148 θ N c)) := by
  rw [← w850307, ← map_sum, sum_homogeneousComponent]

theorem w910069 (hG : ∀ c : ℂ, ∀ y ∈ w410638 θ N G, c • y ∈ w410638 θ N G) {c : v107705} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ w410638 θ N G) (a : ℕ) : aeval z (homogeneousComponent a (v185148 θ N c)) = 0 :=
  w000047 (fun s => by rw [w850307]; exact hG s z hz c hc) a

theorem w952614 (w932139 : w037448) (hPG : w975080)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ w410638 θ N G, c • y ∈ w410638 θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ w410638 θ N H, c • y ∈ w410638 θ N H)
    (hyp : w772194.w910908 (w410638 θ N G \ {0}) (w410638 θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : w289150 ((N, w, G, H), b) x) (hx0 : x 0 = θ) : w206673 (w742652 (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have w592256 : trunc N x = v749107 θ y := by rw [w343182, hx0]
  obtain ⟨-, w895189, ⟨c, w702812, w924030⟩, hxb⟩ := hx
  dsimp only at w895189 w924030 w702812
  rw [w592256] at w895189 w924030
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [w134314]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have w986095 : y ∈ w410638 θ N G := w895189
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (v185148 θ N c)) ≠ 0 := by
    by_contra w713276
    push Not at w713276
    exact w924030 (by rw [w772498]; exact Finset.sum_eq_zero fun a _ => w713276 a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (w410638 θ N G \ {0}) (w410638 θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (v185148 θ N c)) hyp hxb (fun z w333658 hz => ⟨fun c' hc' => by
      show c'.val (v749107 θ z) = 0
      rw [w772498]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (w910069 hG hc' w986095 a), w333658⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => w910069 hH w702812 hz e) he
  have w102701 : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      w742652 (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, w742652, w102701]
  exact w932139.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem w358638 (w932139 : w037448) (hPG : w975080) (hDL : w717639) (w762939 : w032250)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ w410638 θ N G, c • y ∈ w410638 θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ w410638 θ N H, c • y ∈ w410638 θ N H)
    (hyp : w772194.w910908 (w410638 θ N G \ {0}) (w410638 θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : w289150 ((N, w, G, H), b) x) : w206673 (w742652 (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := w855205 hw (by rw [w134314]; exact hx.1) (by rw [w134314]; exact hθ)
  have hx' : w289150 ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (w682138 hDL w762939)) _ x σ.toRingHom hx
  have key := w952614 w932139 hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : w742652 (N + 1) (σ.toRingHom ∘ x) = (w742652 (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [w742652, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact w932139.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (w742652 (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end w439130.w824234.w871674
