import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w977779

variable {M : v827334} {Γ : w233111 M}

theorem w129337 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : w214054 Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem w152252 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : w214054 Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem w976237 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : w214054 Γ Q A) (hW : w685947 W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := w129337 hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := w152252 hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem w410179 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : w214054 Γ Q A) (hW : w685947 W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := w152252 hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have w537358 : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' w537358) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem w516425 (w296653 : w625153) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : w214054 Γ Q A) (hA' : w214054 Γ Q A') : A = A' := by
  obtain ⟨-, w492572, -, w547309⟩ := w296653.w580426 M.K Γ.L Γ.V Γ.ρ Q Γ.w069986
  have dom : ∀ A : Subalgebra M.O M.K, w214054 Γ Q A → w685947 w492572 (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (w547309 ⟨x, w129337 hA hx⟩).1.2 (w152252 hA ⟨x, w129337 hA hx⟩ hx)
    · exact hA.unit ⟨x, w129337 hA hx⟩ hx ((w547309 ⟨x, w129337 hA hx⟩).2.1 h)
  exact (w296653.w581350 M Γ Γ Q Q A A' hA hA').1 w492572 (dom A hA) (dom A' hA')

end w977779

theorem w977779 : w738129 := by
  classical
  intro w296653 w868705 w743664 w246785 M Γ P₀ T B hO y hy
  have w577631 : w733139 M.w961102 T := fun c hc => by
    obtain ⟨J, w513829, hu⟩ := hO.w050328 c hc
    exact ⟨J, fun f hf P hP => w513829 f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have w225198 : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have w776291 : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, w971338, w654133⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with w134855
    have hD := hO.w630204
    have := hD.fraction
    have w758293 : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, w713276⟩ := w225198 P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact w713276 (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, w469865, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have w347446 : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero w469865 (Subtype.ext h0)
      refine ⟨d2, d2.2, w347446, ?_⟩
      by_contra w112245
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (w758293 P (w776291 P hP) hF _ d2.2)) (not_lt.1 w112245)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (w758293 P (w776291 P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d w811978 w579870 w672845 using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have w002924 : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => w811978 P (hT.mem_toFinset.1 hP)
    have w362760 : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => w579870 P (hT.mem_toFinset.1 hP)
    have w586651 : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (w672845 P hP)
      exact (P.valuation_le_one_iff _).2 (w758293 P (w776291 P hP) (w225198 P hP).1 _
        (w811978 P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := w296653.w805307 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact w362760 ((Valuation.zero_iff _).1 ha)
    have w107972 : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, w107972⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 w107972.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (w758293 P hP hF e0 w002924)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((w225198 P hP).1 a⁻¹))) (w586651 P hP)
  have w648928 : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 w654133.le
  set w951878 : Γ.V := ⟨e, w648928⟩ with w022941
  have w194284 : Γ.ρ w951878 ≠ 0 := by
    obtain ⟨h0, -⟩ := w296653.w580426 M.K Γ.L Γ.V Γ.ρ ⊤ Γ.w069986
    intro h; have := (h0 w951878).1 h; rw [show w951878.1 = e from rfl, w654133] at this
    exact lt_irrefl _ this
  obtain ⟨B', w979556, hB'⟩ := hO.fibre
  have w375812 : IsDedekindDomain B'.toSubring := hB'.w535623
  have w257526 : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have w665837 : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [w979556]; rfl
  have w527390 : Γ.ρ w951878 ∈ B'.toSubring := (w665837 _).2 ⟨w951878, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    w214054 Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have w007697 : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact w977779.w152252 hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((w296653.w380585 Γ.L B'.toSubring w375812 w257526).2.1 (Γ.ρ w951878)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := w296653.w621063 Γ.L B'.toSubring w375812 w257526 hfin.toFinset tgt (Γ.ρ w951878)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have w823800 : f ∈ B'.toSubring := by
    refine (w296653.w380585 Γ.L B'.toSubring w375812 w257526).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ w951878 ∈ Q := hQ w527390
      have : f = Γ.ρ w951878 * ((Γ.ρ w951878)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (w007697 Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (w665837 f).1 w823800
  refine ⟨g.1, hgB, fun P hP W w325611 w292249 => ?_⟩
  have w776989 : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 w325611 ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, w712313⟩ := w868705 M Γ W w292249
  obtain ⟨-, w569719⟩ := w246785 M Γ P₀ T B hO P hP W w325611 w292249
  obtain ⟨hBA, hyA⟩ := w569719 Q A hA w712313
  obtain ⟨a, w772803, ha⟩ := (hyA y).1 (hy P hP W w325611 w292249)
  have w261986 : (A : Set M.K) ⊆ P := fun x hx => w325611 (w712313.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, w977779.w129337 hA w772803⟩, P, hP, A, hA, w772803, w261986, ha⟩
  obtain ⟨P', hP', A', hA', w900486, w548757, ha'⟩ := hex.choose_spec
  have w732227 : A' = A := w977779.w516425 w296653 hA' hA
  subst w732227
  have w717890 : P' = P := (w743664 M Γ Q A' T hA w577631 w225198 P hP w261986).1 P' hP' w548757
  subst w717890
  set a' := hex.choose with w178485
  have w351318 : tgt Q = Γ.ρ a' := dite_eq_left hex
  have w621703 : Q.valuation (Γ.ρ w951878) < 1 :=
    w977779.w410179 hA w712313 w951878 (hBA heB) (w776989 e (w971338 P' hP'))
  have w403273 : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun w660186 => ?_⟩
    · obtain ⟨g', w795359, rfl⟩ := (w665837 z).1 hz
      exact w977779.w152252 hA g' (hBA w795359)
    · have h3 : Q.valuation (Γ.ρ w951878) * Q.valuation (Γ.ρ w951878)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ w194284, map_one]
      have : Q.valuation (Γ.ρ w951878) * Q.valuation (Γ.ρ w951878)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 w660186)) w621703
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q w403273
  rw [w351318] at h1
  have w741467 : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ w951878 * ((Γ.ρ w951878)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) w621703
  have w207513 : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem w900486 (hBA hgB)
  have w537358 := w977779.w976237 hA w712313 (a' - g) w207513 w741467
  have w390048 := w776989 _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ w390048 w537358

end w439130.w285463
