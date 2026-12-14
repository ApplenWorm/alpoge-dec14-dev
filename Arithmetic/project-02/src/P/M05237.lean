import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w928076 : w062037 := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.w537204.w482450
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have w283160 := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(w283160 15).2.2.1 (w652686 ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine w173369 (((w283160 15).1 _).mpr fun β => ?_)
    have m := ((w283160 7).1 a).mp ha β
    have m' := ((w283160 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, w271445, w630743, w367541, -⟩ := id β
    refine w936560 (fun φ => w360801 M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ w630743 _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((w283160 7).1 a).mp ha β
      have m' := ((w283160 7).1 a').mp ha' β
      exact e .. ▸ w630743 _ _ (w367541 _ m _ ((de β _ m').2 hβ)) (w367541 _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact w367541 _ (M.w766522 hC hM.tow398337 β hc) _ h
  have m := ((w283160 7).1 a).mp ha β
  have m' := ((w283160 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.v494659 (if β ∈ S.v259673 then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (w877358.v089108 _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [v951689]
  rw [e, hM.w315292 _ _ _ (hM.w585049 m.2.1 (de β _ m').1.2.1) (hM.w585049 n'.2.1 (de β _ m).1.2.1),
    hM.w574632 _ _ _ m.2.1 (de β _ m').1.2.1, hM.w574632 _ _ _ n'.2.1 (de β _ m).1.2.1, hM.w241795 m'.2.1]
  refine ⟨fun w456038 w475049 => ?_, fun hn k => hC.w252861 _ _ _ _ _ _ (by simpa using β.2.w058150 hC.w633397 g1 (r2 hn k))
    (by simpa using β.2.w058150 hC.w633397 (β.2.w621548 hC.w633397 k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 w475049
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => w456038 ((w877358.v089108 _ hC g1).mpr (.inl h))
  have w802905 := hC.w633397 _ _ β.2 _ _ a0 s0
  rw [(w877358.v385516 _ hC a0 g1).mp w456038, s1, zero_add] at w802905
  rcases β.2.w058150 hC.w633397 (β.2.w621548 hC.w633397 (.inr w475049.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, w802905⟩
  · refine ⟨fun h' => ?_, (β.2.w762136 hC (mul_ne_zero a0 s0) (by omega)).trans w802905⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.v755959 hC.w633397] at w802905
    omega

end w439130.w893729.Loc
