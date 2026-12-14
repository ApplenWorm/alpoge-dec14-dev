module
public import P.M62425

@[expose] public section

noncomputable section

namespace w439130.w165611

namespace w838222

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def w703052 (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma w702278 {x : Fin 2 → E} (hx : x ≠ 0) : w703052 E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [w703052] using this

lemma w527230 (a : E) (x : Fin 2 → E) : w703052 E (a • x) = (a : F) • w703052 E x := by
  funext i
  simp [w703052]

def w471902 (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (w703052 E Q.rep) (w702278 E Q.rep_nonzero)

lemma w881347 (x : Fin 2 → E) (hx : x ≠ 0) :
    w471902 E (Projectivization.mk E x hx) = Projectivization.mk F (w703052 E x) (w702278 E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold w471902
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, w527230]⟩

end w838222

open w838222 in
theorem w442982 : w838222 := by
  intro w586463 w946861 F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.w504043 (w703052 E x) →
      Projectivization.mk F (w703052 E x) (w702278 E hx) ∈
        w471902 E '' {Q : Projectivization E (Fin 2 → E) | h.w504043 Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, w881347 E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.w504043 (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, w946861 _ _ h _ _ a.ne_zero, w586463 F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep} ⊆
      w471902 E '' {Q : Projectivization E (Fin 2 → E) | h.w504043 Q.rep} := by
    intro P hP
    have hP' : f.w504043 P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have w573381 : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : w703052 E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [w703052]
      have hfx : f.w504043 (w703052 E ![1, 0]) := by
        rw [hc', ← w946861 _ _ f _ _ h0, ← w573381]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← w573381]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have w573381 : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.w504043 ![t, 1] := by
        rw [← w946861 _ _ f _ _ h1, ← w573381]
        exact hP'
      have w021880 := hE t htp
      have hx : (![⟨t, w021880⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : w703052 E ![⟨t, w021880⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [w703052]
      have hfx : f.w504043 (w703052 E ![⟨t, w021880⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← w573381]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep}.encard
      ≤ (w471902 E '' {Q : Projectivization E (Fin 2 → E) | h.w504043 Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.w504043 Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end w439130.w165611
