import P.M08194

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

private theorem w431465 {𝔏 : Type} [Lattice 𝔏] [w919496 𝔏] {a b : 𝔏} (hab : a ≤ b) : w919496.rel a b = 0 := by
  simp [w919496.rel, inf_eq_left.mpr hab]

theorem w412570 : w924553 := by
  unfold w924553 w522045
  intro w168678 w422018 w034648 _ w031577 hRS hW w902435 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set w589363 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, w723197⟩ := hRS T hH.wf r hr
  obtain ⟨w348334, w279059⟩ := w723197 f hf
  have w595572 : w756867 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have w384016 := w034648 T s m hH f.P w348334
  have w691526 := w034648 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨w279059, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have w240261 : w756867 (up T s false f.P) + w756867 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := w031577 T s m hH false f.P
    have h2 := w031577 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : w756867 (w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ)) : w689164 (w439130.w667447 T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * w756867 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (w595572.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * w756867 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.w699220 r hr f hf S (P ⊓ O) K
  have e2 := L.w101339 r hr f hf (P ⊓ O) K
  have w028000 : P ⊓ O ≤ K := (w902435 T s L.val r).2 f hf
  rw [w431465 w028000, mul_zero] at e2
  have w694113 := L.w144267 r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have w033666 := L.w699220 r hr f hf S w589363 O
  have w574061 := L.w101339 r hr f hf S P
  have w727708 := L.w101339 r hr f hf S w589363
  have w586233 := w422018 T s m dp w ε L hH hε hw r hr f hf
  have w734877 := w168678 T s m dp w ε L hε none _ _ w384016 w691526 w240261
  change L.w899098 r f S (P ⊓ O) ≤ L.w899098 r f S P + L.w899098 r f S O + L.io P O at w694113
  change L.io P O ≤ 3 * w * ε at w734877
  change L.w899098 r f S K ≤ c * (w919496.rel S P + w919496.rel S w589363) + 10 * w * ε
  rw [mul_add]
  linarith

end w439130.E.w541061
