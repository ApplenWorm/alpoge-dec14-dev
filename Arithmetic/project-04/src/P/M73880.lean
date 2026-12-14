import P.M32657
import P.M99259
import P.M69567
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w258468.w818016.Y
open MvPolynomial IntermediateField Set GT w756626 w930540 w077334.w618655 Function
open w955610 (w001567)
open E291425 (w687479)
open Fintype (card)
variable {K σ : Type} [Field K] [Fintype σ] {w : σ → K} {g n : ℕ}

theorem v121055 {ι : Type} (y : ι → K) [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (j : E →+* K) (x : ι → E), j ∘ x = y ∧ adjoin ℚ (range x) = ⊤ := by
  let E := Subfield.closure (range y)
  let x : ι → E := fun i => ⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, E.subtype, x, rfl, top_le_iff.1 fun a _ => ?_⟩
  obtain ⟨b, m, e⟩ := (Subfield.closure_le (t := (adjoin ℚ (range x)).toSubfield.map E.subtype)).2
    (range_subset_iff.2 fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ m
theorem v469795 {k ι : Type} [Field k] [Algebra k K] [Finite ι] {y : ι → K} (top : adjoin k (range y) = ⊤) :
    ∃ (r : ℕ) (φ : Fin r → ι), IsTranscendenceBasis k (y ∘ φ) := by
  have := isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge trivial⟩ : adjoin k (range y))⟩
  obtain ⟨T, hT, b⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have := ((finite_range y).subset hT).to_subtype
  choose φ hφ using fun i => hT ((Finite.equivFin T).symm i).2
  exact ⟨_, φ, (funext hφ : y ∘ φ = (↑) ∘ (Finite.equivFin T).symm) ▸ (isTranscendenceBasis_equiv _).2 b⟩
theorem w838459 {A B ι : Type} [Field A] [CharZero A] [Field B] [CharZero B] (j : A →+* B) (x : ι → A) (P : MvPolynomial ι ℚ) :
    aeval (j ∘ x) P = 0 ↔ aeval x P = 0 := by
  rw [show aeval (j ∘ x) P = j (aeval x P) from (comp_aeval_apply x j.toRatAlgHom P).symm, map_eq_zero]

variable [Algebra w687479 K]
theorem w539151 (ids : w511577) (w807418 : w803620.w825979) (s : w179820 g w) (top : adjoin w687479 (range w) = ⊤) (gt : w909576 w687479 K) (e : Fin (card σ) ≃ σ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin n → Fin (card σ)) (j : E →+* K), j ∘ x = w ∘ e ∧
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, w854558 (U 40 (g + g)) (x ∘ T) (x b)) ∧ w909576 ℚ E ∧
      IsTranscendenceBasis w687479 (w ∘ e ∘ T) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  obtain ⟨E, _, _, j, x, hx, w370229⟩ := v121055 (w ∘ e)
  obtain ⟨n, T, b⟩ := v469795 (y := w ∘ e) (by rwa [e.surjective.range_comp])
  have le := Fintype.card_le_of_injective T (Injective.of_comp b.1.injective)
  rw [Fintype.card_fin (card σ)] at le
  have sz : ∀ b, w854558 (U 40 (g + g)) (x ∘ T) (x b) := fun l => by
    obtain ⟨H, h0, h1, h2⟩ := ((ids K σ (Fin n) (g + g) (add_le_add s.1 (le.trans s.1)) w _ b.1).2.2 (s.mono le_self_add)
      (range_comp_subset_range (e ∘ T) w) (e l) (mem_algebraicClosure_iff.2 (b.isAlgebraic_field.isAlgebraic _))).2
    refine ⟨H, h0, h1, (map_eq_zero j).1 ((comp_aeval_apply _ j.toIntAlgHom H).trans (Eq.trans ?_ h2))⟩
    congr 2
    ext o
    cases o
    exacts [congrFun hx _, congrFun hx _]
  have i : AlgebraicIndependent ℚ (x ∘ T) := .of_comp j.toRatAlgHom (by
    rw [show j.toRatAlgHom ∘ x ∘ T = (w ∘ e) ∘ T from congrArg (· ∘ T) hx]
    exact b.1.restrictScalars (algebraMap ℚ w687479).injective)
  have tb : IsTranscendenceBasis ℚ (x ∘ T) := i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin ℚ (range (x ∘ T))) E).restrictScalars ℚ)).2
      (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (of_not_not fun c => ?_))) (w370229.ge trivial))⟩)
  · refine ⟨E, _, inferInstance, n, x, T, j, hx, w370229, tb, sz, w807418 ℚ w687479 K E j.toRatAlgHom (show FG ⊤ from w370229 ▸ fg_adjoin_of_finite (finite_range x))
      ⟨top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨x (e.symm l), by simpa using congrFun hx (e.symm l)⟩))),
        b.cardinalMk_eq_trdeg.symm.trans tb.cardinalMk_eq_trdeg⟩ gt, b⟩
  · obtain ⟨H, h0, -, h2⟩ := sz l
    exact h0 ((((i.option_iff_transcendental _).2 c).restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h2)

theorem v452872 (ids : w511577) (w807418 : w803620.w825979) (s : w179820 g w) (gt : w909576 w687479 (adjoin w687479 (range w))) (nb : adjoin w687479 (range w) ≠ ⊥)
    (e : Fin (card σ) ≃ σ) : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin (n + 1) → Fin (card σ)),
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, w854558 (U 40 (g + g)) (x ∘ T) (x b)) ∧ w909576 ℚ E ∧
      AlgebraicIndependent w687479 (w ∘ e ∘ T) ∧ ∀ y : σ → w687479, w001567 w687479 w ≤ w001567 w687479 y → ∀ (F : Type) [Field F] [CharZero F] (φ : F →+* w687479)
        (y' : Fin (card σ) → F), φ ∘ y' = y ∘ e → w001567 ℚ x ≤ w001567 ℚ y' := by
  let A := adjoin w687479 (range w)
  let u : σ → A := fun i => ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin w687479 (range u) = ⊤ := lift_injective A (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have id : w001567 w687479 u = w001567 w687479 w := Ideal.ext fun P => (map_eq_zero_iff A.val Subtype.val_injective).symm.trans
    (Eq.congr_left (comp_aeval_apply u A.val P))
  obtain ⟨E, _, _, n, x, T, j, hx, a1, a2, a3, w560602, b⟩ := w539151 ids w807418 (w := u) ⟨s.1, id ▸ s.2⟩ top gt e
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap w687479 A).injective
  cases n with
  | zero =>
    have := b.isEmpty_iff_isAlgebraic.1 inferInstance
    refine (nb (eq_bot_iff.2 fun a m => ?_)).elim
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := w687479) (K := A)).2 ⟨a, m⟩
    exact IntermediateField.mem_bot.2 ⟨c, congrArg Subtype.val e⟩
  | succ n =>
    refine ⟨E, _, inferInstance, n, x, T, a1, a2, a3, w560602, b.1.map' (f := A.val) Subtype.val_injective, fun y h F _ _ φ y' e' P p => ?_⟩
    have := (id.trans_le h) (x := rename e (map (algebraMap ℚ w687479) P)) (by
      change aeval u _ = 0
      rw [aeval_rename, aeval_map_algebraMap, ← hx]
      exact (w838459 j x P).2 p)
    change aeval y _ = 0 at this
    rw [aeval_rename, aeval_map_algebraMap, ← e'] at this
    exact (w838459 φ y' P).1 this

theorem v122109 (w455305 : w316072) (w712678 : w314714) {f : Fin (n + 1) → σ} (i : AlgebraicIndependent w687479 (w ∘ f)) (c : card σ ≤ g) :
    ∃ P ∉ w001567 w687479 w, v071449 (U 4 g) P ∧ ∀ y : σ → w687479, (w536890 g (y ∘ f) ∨ w536022 (U 1 g) (y (f 0))) → eval y P = 0 := by
  have w747348 : g + 65536 ≤ U 1 g := w648175 0 g
  have w583709 : g + 65536 ≤ U 2 g := w648175 1 g
  have w379032 := Injective.of_comp i.injective
  obtain ⟨P, p1, p2, w042049⟩ := ((w712678 K σ Empty (U 2 g) (by simp; omega)).2.2.1 (w001567 w687479 w) (RingHom.ker_isPrime _)).1
  refine ⟨P, p1, p2.mono (w018871 le_rfl), fun y h => ?_⟩
  suffices ∃ Q ≠ 0, v071449 (U 2 g) Q ∧ aeval (y ∘ f) Q = 0 by
    obtain ⟨Q, q0, w087246, w105579⟩ := this
    obtain ⟨R, rfl⟩ := w042049 (rename f Q) (fun c => q0 (i.eq_zero_of_aeval_eq_zero Q ((aeval_rename _ _ _).symm.trans c))) (w087246.w876644 (by omega) w379032)
    rw [map_mul, eval_rename, ← coe_aeval_eq_eval]
    exact mul_eq_zero_of_left w105579 _
  have le := (Fintype.card_le_of_injective f w379032).trans c
  rcases h with ⟨H, h0, h1, h2⟩ | h
  · exact ⟨_, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ w687479).injective_int)).2 h0,
      ((w455305 K _ Empty g (by simpa using le)).2.2.1 H h1).mono (by omega), by rwa [aeval_map_algebraMap]⟩
  · have := ((w455305 K (Fin (n + 1)) (Fin 2) (U 1 g) (by rw [Fintype.card_fin 2]; omega)).2.1 ![C (y (f 0)), monomial (Finsupp.single 0 1) ((-1 : ℤ) : w687479)]
      (Fin.forall_fin_two.2 ⟨w907492 (by omega) h, w229669 (by omega) (w431187 (by simp; omega)) (by simp; omega)⟩)).1
    refine ⟨_, fun c => ?_, this.mono (w018871 le_rfl), by simp [eval_monomial]⟩
    simpa [eval_monomial] using congrArg (MvPolynomial.eval fun _ => y (f 0) + 1) c

theorem w086941 (g : ℕ) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* w687479), Module.finrank ℚ F ≤ U 1 g ∧
    (NumberField.discr F).natAbs ≤ U 1 g ∧ (∀ a ∈ w036667 g, ∃ b, φ b = a) ∧ ∀ b (c : ℕ), g ≤ c → Height.logHeight₁ b ≤ c → w536022 (U 1 c) (φ b) := by
  obtain ⟨i, a, b⟩ := (v952775 g).2.2.2.2.2.2
  refine ⟨w036667 g, _, i, (w036667 g).subtype, a.trans (w545763 (w187501 0 _)), b.trans (w545763 (w187501 0 _)), fun a m => ⟨⟨a, m⟩, rfl⟩,
    fun x c l h => ((v952775 c).2.2.1 _ (w290951 l x.2) ?_).mono (w545763 (w187501 0 _))⟩
  have e : w744256.v154339 x.1 = Height.logHeight₁ x / Module.finrank ℚ (w036667 g) := w744256.w570065.w894305 ⟨w036667 g, i.to_finiteDimensional⟩ x
  exact e.trans_le ((div_le_self (Height.zero_le_logHeight₁ x) (Nat.one_le_cast.2 Module.finrank_pos)).trans h)
end w258468.w818016.Y
