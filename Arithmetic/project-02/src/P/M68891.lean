import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w945692

variable {L : Type} [Field L] {S : w753444 L}

def v749107 (β : S.w931005) (i : S.ι) : v211053 L (S.K i) :=
  v211053.v588356 fun P => if (⟨i, P⟩ : S.w931005) = β then 1 else 0

theorem w078182 (β : S.w931005) (i : S.ι) (P : w877358 L (S.K i)) :
    v749107 β i P = if (⟨i, P⟩ : S.w931005) = β then 1 else 0 := by
  unfold v749107
  rw [v211053.w436091]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.w931005) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.w931005) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem w492947 (β : S.w931005) : v749107 β β.1 β.2 = 1 := by
  rw [w078182]
  exact if_pos rfl

theorem w938719 (β : S.w931005) (i : S.ι) : 0 ≤ v749107 β i := by
  intro P
  rw [w078182]
  split_ifs <;> simp

theorem w563833 (β : S.w931005) (i : S.ι) : (v749107 β i).v957260 ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : v749107 ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [w078182, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.w931005) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, v211053.v957260, Finsupp.sum_single_index rfl]
  · have e : v749107 ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.w931005) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [w078182, if_neg h1]
      rfl
    rw [e, v211053.v957260, Finsupp.sum_zero_index]
    norm_num

theorem w853730 (i : S.ι) (P : w877358 L (S.K i)) : 0 ≤ S.w426872 i P := by
  unfold w753444.w426872
  by_cases h : (Function.support fun P : w877358 L (S.K i) =>
      (if (⟨i, P⟩ : S.w931005) ∈ S.v259673 then (1 : ℤ) else 0)).Finite
  · rw [v211053.w436091 _ h]
    split_ifs <;> simp
  · unfold v211053.v588356
    rw [dif_neg h]
    simp

theorem w927807 {β : S.w931005} (hβ : β ∈ S.v259673) : S.w426872 β.1 β.2 = 1 := by
  unfold w753444.w426872
  rw [v211053.w436091]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.v259673.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end w945692

theorem w945692 : w640535 := by
  intro k hR hO w513829 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : w325526 := k.w482450
  have hMod : w887255 X b.1 M := k.v034729 hB X hM
  have hV := hM.tow398337
  have w357647 := hG.ne β
  have w039175 := hG.ne (S.w224517 β)
  have w778329 : G β / G (S.w224517 β) ∈ M.v129527 (S.w224517 β) := by
    have h := hG.w224517 (S.w224517 β)
    rwa [S.w460929] at h
  have hA : ∀ c ∈ M.v129527 β, ∀ γ : S.w931005,
      (if γ = β ∨ γ = S.w224517 β then c * G β else 0) / G γ ∈ M.v129527 γ ∧
      (if S.w224517 γ = β ∨ S.w224517 γ = S.w224517 β then c * G β else 0) =
        (if γ = β ∨ γ = S.w224517 β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.w224517 γ = β ∨ S.w224517 γ = S.w224517 β) ↔ (γ = β ∨ γ = S.w224517 β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.w460929]
        · left
          exact S.w818513 h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.w460929]
    by_cases h : γ = β ∨ γ = S.w224517 β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self w357647, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.w224517 β)).mul_mem
          (show c ∈ M.v129527 (S.w224517 β) by rw [M.w873980]; exact hc) w778329
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, w483355⟩ := w513829 L Ω F t hB X b S M hM G (w945692.v749107 β)
      (fun γ => if γ = β ∨ γ = S.w224517 β then 1 * G β else 0) hG
      (fun i => ⟨w945692.w938719 β i, by
        have h1 := w945692.w563833 β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := w483355 β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self w357647] at h1
    have hi : (1 : ℤ) ≤ w945692.v749107 β β.1 β.2 + S.w426872 β.1 β.2 := by
      have := w945692.w853730 β.1 β.2
      rw [w945692.w492947]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
    rw [map_one, ← hV.w668737 β.1, ← hV.w286203 (hφ β).2.1 (by simp)]
    exact β.2.w826404 hi h1
  · intro hd
    have w484628 := hM.par β
    obtain ⟨φ, hφ, w483355⟩ := w513829 L Ω F t hB X b S M hM G
      (fun i => w945692.v749107 β i + w945692.v749107 (S.w224517 β) i)
      (fun γ => if γ = β ∨ γ = S.w224517 β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (w945692.w938719 β i) (w945692.w938719 _ i), by
        have h1 := w945692.w563833 β i
        have h2 := w945692.w563833 (S.w224517 β) i
        have h3 := hd i
        show S.d i + (w945692.v749107 β i + w945692.v749107 (S.w224517 β) i).v957260 < w246623 M G i
        rw [v211053.w763942]
        omega⟩)
      (hA _ w484628.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := w483355 β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          w945692.v749107 β β.1 β.2 + w945692.v749107 (S.w224517 β) β.1 β.2 + S.w426872 β.1 β.2 := by
        have e1 := w945692.w492947 β
        have e2 := w945692.w938719 (S.w224517 β) β.1 β.2
        have w694113 := w945692.w853730 β.1 β.2
        by_cases hn : β ∈ S.v259673
        · have w033666 := w945692.w927807 hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.w224517 β = β := S.w104225.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self w357647, mul_one,
        hV.w286203 (hφ β).2.1 w484628.1.2.1] at h1
      have w367731 := β.2.w826404 hi h1
      have hp1 : β.2.v494659 1 (M.red β.1 (M.par β)) := Or.inr w484628.2.1.ge
      have hs1 : β.2.v494659 1 (M.red β.1 (φ / G β)) := by
        have h := hC.w252861 _ _ β.2 1 _ _ (β.2.w826404 (by norm_num) w367731) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := w484628.2.1
        rw [h, w877358.v511322] at h'
        norm_num at h'
      by_contra w713276
      have w344415 : β.2.v494659 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.w305260 hC.w633397 hC.w252861 w344415 w367731
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := w484628.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, w672386⟩ := w484628.2.2 hn
      have hpo := hM.par (S.w224517 β)
      have hvo : M.v (S.w224517 β).1 (M.par (S.w224517 β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.w156057 _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, w877358.v511322] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.w224517 β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.w224517 β).1) w672386
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := w483355 (S.w224517 β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ w945692.v749107 β (S.w224517 β).1 (S.w224517 β).2 +
          w945692.v749107 (S.w224517 β) (S.w224517 β).1 (S.w224517 β).2 + S.w426872 (S.w224517 β).1 (S.w224517 β).2 := by
        have e1 := w945692.w492947 (S.w224517 β)
        have e2 := w945692.w938719 β (S.w224517 β).1 (S.w224517 β).2
        have w033666 := w945692.w927807 (S.w093545.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.w224517 β).1 ((φ - M.par β * G β) / G (S.w224517 β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.w719955 (hφ (S.w224517 β)).2.1 (hV.w585049 w484628.1.2.2 w778329.2.1)
      have hu : M.v (S.w224517 β).1 (G (S.w224517 β) / G β) ≤ 1 := (hG.w224517 β).2.2
      have w204069 : G (S.w224517 β) / G β ∈ M.v129527 (S.w224517 β) := by
        rw [M.w873980]
        exact hG.w224517 β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.w224517 β) * (G (S.w224517 β) / G β) := by
        field_simp
        ring
      rw [heq, hV.w315292 _ _ _ w484628.1.2.2 (hV.w585049 hq hu), hV.w574632 _ _ _ hq hu,
        (hV.w156057 _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.w224517 β).2.w058150 hC.w633397 ((S.w224517 β).2.w826404 hi h2)
        (hMod.value (S.w224517 β) _ w204069).1
      rwa [add_zero] at h

end w439130.w893729.v084879
