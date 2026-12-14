import P.M26435
import P.M68881

set_option autoImplicit false
noncomputable section
namespace w258468.w623922.Y
open MvPolynomial IntermediateField Set GT w803620 Module NumberField w439130.v518328
theorem w338592 (w676138 : w846000) (w102785 : w866873) (sub : w456900) (V : w872511.w380666) {G : ℕ → ℕ} (mono : Monotone G) (Lv : w439130.w680124.w175543 G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (w646213 : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, w077334.w618655.w854558 g (x ∘ T) (x b)) (gt : w909576 ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (w398810 : (discr F).natAbs ≤ g) (sp : w955610.w001567 ℚ x ≤ w955610.w001567 ℚ y) :
    w077334.w618655.w536890 (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have w830720 : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (w830720.trans w646213) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, w357546, f, r, ind⟩ := w229921 w676138 sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := w257994 w357546
  let X : w379801 M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact w357546.dual i j }
  have size : X.v074912 (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact w236497 (w827313 (x ∘ T)) (by omega)
    · exact w236497 (sz b) (by omega)
  have sec : ∀ i, X.w884518 (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b w269440 _ _ => by
    obtain ⟨-, w408590, w, -, h⟩ := w269440
    obtain ⟨u, p, q, c⟩ := w674872 (r i).2 (r i).1 m0 (w331963 w102785 gt.1 (r := n - 1) w tb (by omega) w408590 h)
    have e : X.v542752 u = w955610.w527511 D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : v655071 (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold w439130.v518328.v655071
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine w001209 fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, w136660 _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (w754557 y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((w754557 x P).trans e))))).imp (fun h => ?_) fun h i => w950578 w398810 ((w161048 y i).trans (h.trans ?_))
  · exact w236497 (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem w864067 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (sub : w803620.w456900) : w258468.Y.w320159 := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ w646213 _ x T top tb sz gt F _ _ y dg w398810 sp =>
    w338592 w676138 w102785 sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl w646213 x T top tb sz gt F y dg w398810 sp⟩
end w258468.w623922.Y
