import P.M39371
import P.M37035
import P.M41917
import P.M81964
import P.M50700
import P.M82627

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial Module w439130.V.w618655 w374723
private theorem w991988 {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : w267866 K M)
    (E : IntermediateField F M) : ∃ z' : w267866 K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let w425399 : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have w107972 : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [w267866.val, hy]
  refine ⟨⟨B.map z.A.subtype, w425399.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [w107972 b.2]
      simpa [B] using hb
    · rintro ⟨hy, w716559⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [w107972 hy] at w716559
      exact w716559
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, w425399.comp e.symm.toRingHom⟩ : w267866 K E).val y = w425399 (e.symm ⟨y, hy⟩) := by
      simp [w267866.val, hy]
    rw [h1, w107972 hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 a P) (hab : a ≤ b) :
    v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem w211533 {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : w536890 a t)
    (hab : a ≤ b) : w536890 b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, w586498 hb hab, hz⟩

private theorem w968506 {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : w854558 a y x)
    (hab : a ≤ b) : w854558 b y x :=
  w211533 h hab

private theorem w291260 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w260009 {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem w000244 {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : w536890 a (f ∘ t)) : w536890 a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← w291260, hz, map_zero]

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => w424165 hG x) k b : b ≤ G^[k] b)

private theorem w555006 {K M : Type} [Field K] [Field M] (z : w267866 K M) : z.val 0 = 0 := by
  simp only [w267866.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem w381264 : w839621 := by
  intro hD hE w445687 G G' hL hS hC hV s e n F _ _ t hns w671154 hex
  have hG := hL.1
  have w759487 : ∀ b, b ≤ G b := w424165 hG
  have w453135 : ∀ b, b ≤ G' b := fun b =>
    (w496146 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have w032940 : G (G e) ≤ G' e := (w496146 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (w496146 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have w305489 : G s ≤ G e := hG.1 w671154
  set e' := max e (G s) with w681963
  have w675741 : e' ≤ G e := max_le (w759487 e) w305489
  have w527880 : G e' ≤ G' e := (hG.1 w675741).trans w032940
  have hee' : e ≤ e' := le_max_left _ _
  have w734981 : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have w417284 : G 1 ≤ e' := (hG.1 hs1).trans w734981
  have w915687 : s ≤ e' := w671154.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, w138407, hgen, hlift⟩ := w870639.w165104 G hC s n hns.le
  obtain ⟨w385141, w241891⟩ := w505788.w996701 hD hE τ hτ
  let X : w523590 n := ⟨K, τ, w385141, hτ, w241891, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have w301734 : ∀ a ≤ G' e, ¬ w536890 a t' := fun a ha h =>
    hex (w211533 (w000244 (algebraMap F Ω) h) ha)
  obtain ⟨z', w445545, w101753⟩ := w445687 n K Ω τ t' hτ.1
  have w319278 : ∀ a ≤ G' e, ∀ f, w854558 a τ f → f ∈ z'.A := fun a ha f hf => w101753 a (w301734 a ha) f hf
  have h0 : w854558 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have w925897 : ∀ l, w854558 (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, w108657⟩ := hV e' n X Ω z' (hns.le.trans w915687) (fun f hf => w319278 _ w527880 f hf)
  have w933372 : z'.val ∘ τ = t' := funext fun l => (w445545 l).2
  have w107972 : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((w108657 (Fin n) τ fun l => w968506 (w925897 l) w417284).1 P).1]
    exact congrArg (fun u => aeval u P) w933372
  have hle : s ≤ G' e := w671154.trans (w453135 e)
  have w254445 : ∀ x : Ω, w854558 s t' x → ∃ a, w854558 s τ a ∧ z'.val a = x :=
    w753415.w784286 τ z' s t' hlift (fun f hf => w319278 s hle f hf) w107972 (w301734 s hle)
  let w006051 : Set Ω := Set.range (fun i => z'.val (w i))
  have w559861 : ∀ i, w854558 s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, w152520, hb, hz⟩ := hw i
    refine ⟨H, w152520, hb, ?_⟩
    have w887369 : ∀ o : Option (Fin n), w854558 e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact w968506 (hw i) w915687
      | some l => exact w968506 (w925897 l) w417284
    have key := ((w108657 (Option (Fin n)) (fun o => o.elim (w i) τ) w887369).1 H).1
    have w990265 : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (w445545 l).2.symm
    rw [w990265, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, w555006]
  have w432456 : ∀ v ∈ w006051, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ w006051 := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, w190203, w146431, hqv, w566506⟩ :=
      w753415.w164867 t (fun h => hex (w211533 h hle)) _ (w559861 i)
    refine ⟨q, w190203, w146431, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := w254445 y (w566506 y hy)
    obtain ⟨j, rfl⟩ := w138407 a ha
    exact ⟨j, rfl⟩
  obtain ⟨w184031, w900837, w795580⟩ := w063329.w710404 w006051 (Set.finite_range _) s w432456
  set E := IntermediateField.adjoin F w006051 with w730890
  have := w184031
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, w025065⟩ := w991988 z' E
  have w682047 : ∀ f, w854558 e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (w108657 (Fin r) w (fun i => w968506 (hw i) w915687)).2 (by simpa using hr.trans w734981) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F w006051 ⟨i, rfl⟩)
    exact hsub hc
  have w647462 : ∀ f, w854558 e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨w319278 e (w453135 e) f hf, w682047 f (w968506 hf hee')⟩
  have w336141 : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(w445545 l).1, by rw [(w445545 l).2]; exact E.algebraMap_mem (t l)⟩
  have w355395 : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, w025065 _ (w336141 l), (w445545 l).2]; rfl)
  have w386532 : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    w291260 (algebraMap F Ω) t P
  have w275034 : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨w260009 z'.A τ (fun l => (w445545 l).1) P,
      by rw [w107972, w386532]; exact E.algebraMap_mem _⟩
  have w183938 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [w025065 _ (w275034 P), w107972, w386532]; rfl)
  have w622310 : w006051.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have w549245 : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ w006051.ncard := w795580
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 w622310
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [w759487 s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have w056385 : ∀ i, w i ∈ z.A := fun i => w647462 _ (w968506 (hw i) w671154)
  have himage : E.val '' Set.range (z.val ∘ w) = w006051 := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (w025065 _ (w056385 i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, w025065 _ (w056385 i)⟩
  have w257393 : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (w453135 s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((w759487 (G s)).trans h2s), fun i => w968506 (hw i) (w453135 s)⟩, hgen, ?_⟩
    · exact (congrFun w355395 l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have w315672 : X.v113175 z.val s := by
    intro L _ ρ x hx
    let w532460 : w267866 K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, w532460.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [w267866.val, hy, w532460]
      · simp [w267866.val, hy, w532460]
    have w928899 : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [w355395]
      rfl
    obtain ⟨a, ha, hax⟩ := w753415.w784286 τ w532460 s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => w647462 f (w968506 hf w671154))
      (fun P => by rw [hzρ, w183938, w928899, w291260]; rfl)
      (by rw [w928899]; exact fun h => hex (w211533 (w000244 _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, w900837, w549245, w257393, w647462, w355395,
    fun L _ ρ x hx => hlift L ρ x hx, w315672⟩

end w439130.w705092.Cone
