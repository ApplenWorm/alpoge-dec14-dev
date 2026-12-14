import P.M02721
import P.M62161
import P.M43649
import P.M01451
import P.M33973

noncomputable section

namespace w403962.w300987
open w357961 w439130
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

variable {T : w439130.w673368} {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem w431465 {𝔏 : Type} [Lattice 𝔏] [w919496 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    w919496.rel a b = 0 := by
  simp [w919496.rel, inf_eq_left.mpr hab]

private theorem w175935.w297236 (L : w175935 T s m dp w ε)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w439130.w793557 T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.w117465 r f S S' ≤ 0 := by
  simpa [w431465 h] using L.w775172 r hr f hf S S'

private theorem w038599.v207317 (h : w038599 T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.w394586
  norm_num [h0] at h1

theorem w175935.w624844 (L : w175935 T s m dp w ε) (h : w038599 T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : w439130.v922959 T.ι T.V) (hr : r ∈ T.rules)
    (f : w439130.w793557 T.ι T.V) (hf : f ∈ r.pl) :
    L.w117465 r f (L.w914613 T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.w914613 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.v207317
  have w036058 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : w689164 (w226221 T) := G.w816080.M T.dep s
  set O : w689164 (w226221 T) := G.w816080.v129527 T.dep s
  set Y : w689164 (w226221 T) := .atom (G.w816080.w305471 T.dep s ((r.z, true) : w127686 T) {f.ϖ}
      r.θ)
  set Y' : w689164 (w226221 T) := .atom (G.w816080.w305471 T.dep s (0 : w127686 T) {f.ϖ} (f.g +
      r.θ))
  have w142865 : ((M ⊓ Y) ⊔ O).v783589
      (fun a => w226221.v732368 T m a ∧ w226221.w229208 T (some r.z) a) :=
    w208978 T s m h r.z {f.ϖ} r.θ
      ((w303583 T h.w049450 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have w287946 : ((M ⊓ Y') ⊔ O).v783589
      (fun a => w226221.v732368 T m a ∧ w226221.w229208 T none a) :=
    w709725 T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((w440872 T h.w049450 r hr).2 f hf).2, h.w049450.zero⟩
  have w862527 : w756867 (M ⊓ Y) + w756867 O ≤ 7 * m ^ 2 * 1 :=
    w377767 T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have w290170 : w756867 M + w756867 Y' + w756867 O ≤ 7 * m ^ 2 * 1 :=
    w377767 T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have w079476 := L.w953413 hε (some r.z) (M ⊓ Y) O w142865.1 w142865.2 (by omega)
  have w302924 := L.w953413 hε none M Y' w287946.1.1 w287946.1.2 (by omega)
  have w305471 : L.w117465 r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.w582169 r hr f hf
  have split := L.w771415 r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.w380848 r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have w697829 := L.w410276 r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have w680346 := L.w410276 r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.w297236 hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.w297236 hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.w297236 hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.w297236 hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [w689164.w148012] at w079476 split
  have w793083 : ε ≤ w * ε := by nlinarith
  change L.w117465 r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem w175935.w232517 (L : w175935 T s m dp w ε) (h : w038599 T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : w439130.v922959 T.ι T.V) (hr : r ∈ T.rules)
    (f : w439130.w793557 T.ι T.V) (hf : f ∈ r.pl) :
    L.w117465 r f (L.w914613 T true r.S) (L.w914613 T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (w919496.rel (L.w914613 T true r.S) (L.w914613
          T false f.P) +
        w919496.rel (L.w914613 T true r.S) (L.w914613 T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.w914613 T true r.S
  set K := L.w914613 T false (r.K T.o)
  set P := L.w914613 T false f.P
  set O := L.w914613 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.w914613 T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.v207317
  obtain ⟨w348334, w709868⟩ := (w440872 T h.w049450 r hr).2 f hf
  have w595572 : w756867 f.P ≤ T.k :=
    ((w303583 T h.w049450 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := w709725 T s m h f.P w348334
  have hO := w709725 T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨w709868, h.w049450.zero⟩
  have w240261 : w756867 (w124215 T s false f.P) +
      w756867 (w124215 T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := w377767 T s m h false f.P
    have h2 := w377767 T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * w756867 f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (w595572.trans h.w470813)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [w756867] at h2
    nlinarith
  have w028000 : P ⊓ O ≤ K := (w761080 T s L.value r).2 f hf
  have e1 := L.w410276 r hr f hf S (P ⊓ O) K
  have e2 := L.w775172 r hr f hf (P ⊓ O) K
  rw [w431465 w028000, mul_zero] at e2
  have w694113 := L.w380848 r hr f hf (w124215 T s false f.P)
    (w124215 T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have w033666 := L.w410276 r hr f hf S t O
  have w574061 := L.w775172 r hr f hf S P
  have w727708 := L.w775172 r hr f hf S t
  have w586233 := L.w624844 h hε hw r hr f hf
  have w734877 := L.w953413 hε none _ _ hP hO w240261
  change L.w117465 r f S (P ⊓ O) ≤ L.w117465 r f S P + L.w117465 r f S O +
    L.w351697 P O at w694113
  change L.w351697 P O ≤ 3 * w * ε at w734877
  rw [mul_add]
  linarith

end w403962.w300987
