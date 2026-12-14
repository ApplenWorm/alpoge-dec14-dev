module
public import P.M45519
public import P.M60378
public import P.M20375
public import P.M78663
public import P.M64495

@[expose] public section

noncomputable section
namespace w387988.w430892.w525055
open MvPolynomial w439130.V.w618655

private theorem w598539 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : w536890 e v) : w536890 e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (w883088.w075495 f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem w649717 {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : w536890 m fun _ : Unit => x) : w854558 m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem w633200 {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  w883088.w075495 (algebraMap A B).toIntAlgHom v p

private theorem w420331 {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (w883088.w075495 (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem w068408 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w282145 : w493200 G) (S : w192698) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀} {w737203 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (w512847 : S.w470033 g Z w737203 ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, w536890 m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : v992012 m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.v294081 S.E) (x : Fin (S.r + 1) → S.E), S.ω.w402805 w737203 x ∧ q.v753664 x ∧
      (∀ l, w536890 (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have w723505 : ∀ b, b ≤ G b := w932462.w398365 hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with w385051
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, w682047, hsize⟩ :=
    w147652.w484115 S (Ω := AlgebraicClosure K₀) w512847.2.2.1 w512847.2.2.2
  let E : w198150 := w198150.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (w147652.w831373 S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : w854558 (G m) (w147652.w831373 S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, w002415 m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change w854558 m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact w649717 (w598539 (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [w633200]
      exact (map_ne_zero _).2 hF0
    · rw [w633200, map_one, ← map_mul, w385051, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, w854558 (G m) (w147652.w831373 S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (w723505 m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, w246921, ha⟩ := w282145 (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind w682047 hw
  obtain ⟨cg, hcg, w517204⟩ := w192698.w751681 ha0 w246921
  obtain ⟨w', w150854, w217862⟩ := ha (G (G m)) cg (hG.1 (w723505 m)) hcg w517204
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := w217862 (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (w883088.w075495 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, w301403, hρ⟩ := w512847.1
  have hxo : w' (Sum.inl w737203) = 1 := by
    have h := hspec (X (Sum.inl w737203) - 1) (by simp [v, w301403])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have w987718 : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous w987718
    ⟨w737203, hΛ, show w' (Sum.inl w737203) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, w987718⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le w723505 (by norm_num) m
    exact (w147652.w872925 (w150854 (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, w420331]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, w420331, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end w387988.w430892.w525055
