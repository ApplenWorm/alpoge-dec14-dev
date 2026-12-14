import P.M08194

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

variable {T : w439130.w673368} {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem w182208.w837125 (L : w182208 T s m dp w ε) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules)
    {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.w899098 r f S S' ≤ 0 := by
  have h0 : w919496.rel S S' = 0 := by simp [w919496.rel, inf_eq_left.mpr h]
  simpa [h0] using L.w101339 r hr f hf S S'

theorem w572507 : w731391 := by
  intro w168678 _ w696303 w201916 w031577 w962230 w572563 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.w098071
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have w036058 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : w689164 (w588642 T) := G.w816080.M T.dep s (V := w300491 T)
  set O : w689164 (w588642 T) := G.w816080.v129527 T.dep s (V := w300491 T)
  set Y : w689164 (w588642 T) := .atom (G.w816080.w305471 T.dep s ((r.z, true) : w300491 T) {f.ϖ} r.θ)
  set Y' : w689164 (w588642 T) := .atom (G.w816080.w305471 T.dep s (0 : w300491 T) {f.ϖ} (f.g + r.θ))
  have w142865 : ((M ⊓ Y) ⊔ O).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T (some r.z) a) :=
    w696303 T s m hH r.z {f.ϖ} r.θ ((w572563 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have w287946 : ((M ⊓ Y') ⊔ O).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T none a) :=
    w201916 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((w962230 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : w756867 (M ⊓ Y) + w756867 O ≤ w := by
    have h : w756867 (M ⊓ Y) + w756867 O ≤ 7 * m ^ 2 * 1 := w031577 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have w232236 : w756867 M + w756867 Y' ≤ w := by
    have h : w756867 M + w756867 Y' + w756867 O ≤ 7 * m ^ 2 * 1 :=
      w031577 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have w079476 := w168678 T s m dp w ε L hε (some r.z) (M ⊓ Y) O w142865.1 w142865.2 sZ
  have w302924 := w168678 T s m dp w ε L hε none M Y' w287946.1.1 w287946.1.2 w232236
  have con : L.w899098 r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.w315026 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.w144267 r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have w697829 := L.w699220 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have w680346 := L.w699220 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.w837125 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.w837125 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.w837125 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.w837125 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [w689164.w148012, w689164.w325544] at w079476 w302924 split meet
  have w793083 : ε ≤ w * ε := by nlinarith
  show L.w899098 r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end w439130.E.w541061
