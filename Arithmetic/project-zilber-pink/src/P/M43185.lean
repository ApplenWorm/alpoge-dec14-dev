module

public import P.M47837
public import P.M60017

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w503733 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : w327685 x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.w625229 (w320320 u) x R ≤
      w530770 (w560912.v777704 ((w692982 P 𝔟).v892529 (w392221 P (u : ZMod P), 1))) (A.w420401 P x) + v121985 P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with w573381
  have w557112 : (w320320 u).det ≠ 0 := by simp [w320320, Matrix.det_fin_two]
  have hdet' : (w004295 (w155892 P v)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := w516638 P h
  have hL : A.red P (w022620 x R) = w022620 (A.w420401 P x) R := by
    unfold w022620
    rw [v746865.w445812]
    congr 1
  have key : ∀ e, w322504.w553964 (𝔟.w324956 (w320320 u) (2 * R) ⊓ w022620 x R) ≤
      w322504.w553964 (𝔟.w324956 (w320320 u) (2 * R)) + w322504.w553964 ((w692982 P 𝔟).w324956 (w004295 (w155892 P v)) (2 * R) ⊓
        w022620 (A.w420401 P x) R) - w322504.w553964 ((w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) (2 * R) e)) := by
    intro e
    have hj := w970031 u (2 * R) e
    have w246939 := w233088 P u (2 * R) e
    have e1 := w081803 (w194193 (w320320 u) (2 * R) e) (𝔟.b e) (w022620 x R)
    have w418967 : A.red P (𝔟.b e ⊓ (w022620 x R).v663963 (w194193 (w320320 u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (w022620 (A.w420401 P x) R).v663963 (w194193 (w004295 (w155892 P v)) (2 * R) e) := by
      rw [hj, w246939, ← hL]
      exact v746865.w675803 P _ _ _
    have e2 : w322504.w553964 (𝔟.b e ⊓ (w022620 x R).v663963 (w194193 (w320320 u) (2 * R) e)) ≤
        w322504.w553964 (A.red P (𝔟.b e) ⊓ (w022620 (A.w420401 P x) R).v663963 (w194193 (w004295 (w155892 P v)) (2 * R) e)) := by
      rw [← A.w884336 P (𝔟.b e ⊓ (w022620 x R).v663963 (w194193 (w320320 u) (2 * R) e))]
      exact w322504.w168669 w418967
    have w694113 := w081803 (w194193 (w004295 (w155892 P v)) (2 * R) e) (A.red P (𝔟.b e)) (w022620 (A.w420401 P x) R)
    have hsub : (A.red P (𝔟.b e)).map (w194193 (w004295 (w155892 P v)) (2 * R) e) ≤
        (w692982 P 𝔟).w324956 (w004295 (w155892 P v)) (2 * R) :=
      (le_iSup (fun e => (w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) (2 * R) e)) e).trans
        (w910015 P h v (2 * R))
    have w033666 : w322504.w553964 ((A.red P (𝔟.b e)).map (w194193 (w004295 (w155892 P v)) (2 * R) e) ⊓ w022620 (A.w420401 P x) R) ≤
        w322504.w553964 ((w692982 P 𝔟).w324956 (w004295 (w155892 P v)) (2 * R) ⊓ w022620 (A.w420401 P x) R) :=
      w322504.w168669 (inf_le_inf_right _ hsub)
    have w574061 := A.w884336 P (𝔟.b e)
    have hX := w733569 𝔟 w557112 (2 * R) e
    have hm := w322504.w863387 ((𝔟.b e).map (w194193 (w320320 u) (2 * R) e)) (𝔟.w324956 (w320320 u) (2 * R) ⊓ w022620 x R)
    have h7 : (𝔟.b e).map (w194193 (w320320 u) (2 * R) e) ⊓ (𝔟.w324956 (w320320 u) (2 * R) ⊓ w022620 x R) =
        (𝔟.b e).map (w194193 (w320320 u) (2 * R) e) ⊓ w022620 x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have w376869 : w322504.w553964 ((𝔟.b e).map (w194193 (w320320 u) (2 * R) e) ⊔ (𝔟.w324956 (w320320 u) (2 * R) ⊓ w022620 x R)) ≤
        w322504.w553964 (𝔟.w324956 (w320320 u) (2 * R)) := w322504.w168669 (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - w322504.w553964 ((A.red P (𝔟.b e)).map (w194193 (w004295 (w155892 P v)) (2 * R) e))
    linarith
  have hlim := (w470873 P 𝔟 v (2 * R)).const_sub
    (w322504.w553964 (𝔟.w324956 (w320320 u) (2 * R)) + w322504.w553964 ((w692982 P 𝔟).w324956 (w004295 (w155892 P v)) (2 * R) ⊓
      w022620 (A.w420401 P x) R))
  have w513829 := ge_of_tendsto' hlim key
  have w439835 := w657597.w476950 𝔟 w557112 (2 * R)
  have hb := w553190 hfin hdet' (v746865.w267651 P hx)
  have hz := w973589 P v
  simp only [w110438] at hz
  rw [hz] at hb
  have hom : v121985 P 𝔟 v (2 * R) ≤ v121985 P 𝔟 v q := v289214 P h v hq
  unfold w657597.w625229 at hb ⊢
  unfold v121985 at hom
  rw [hrk] at hb
  push_cast at w439835 hom ⊢
  unfold v121985
  linarith

end w883580
