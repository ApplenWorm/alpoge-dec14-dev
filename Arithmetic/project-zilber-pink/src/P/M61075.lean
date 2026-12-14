module

public import P.M47837
public import P.M25606

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

open Classical in
def w520714 (𝔟 : w657597 A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (w637941 P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then w022620 (A.w420401 P y) R
  else ⨆ e, (w682873 P 𝔟 e).map (w194193 (w004295 s) (2 * R) e)

theorem w859922 (y : A.M.F) (R : ℕ) : A.red P (w022620 y R) = w022620 (A.w420401 P y) R := by
  simp only [w022620, v746865.w445812, v746865.w345391]

theorem w557440 {𝔟 : w657597 A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (w637941 P)) :
    A.red P (𝔟.b m ⊓ (w022620 y R).v663963 (w194193 (w004295 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (w520714 P 𝔟 y R s).v663963 (w194193 (w004295 s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [w313428, w313428]
    unfold w520714
    rw [ite_eq_left rfl, ← w859922]
    exact (v746865.w675803 (P := P) (w182073 (2 * R) m) (𝔟.b m) (w022620 y R)).trans inf_le_right
  · unfold w520714
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← v747052.Sub.w122697]
    exact le_iSup (fun e => (w682873 P 𝔟 e).map (w194193 (w004295 s) (2 * R) e)) m

theorem w079612 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (y : A.M.F) (R m : ℕ) :
    w322504.w553964 (M := A.M) (𝔟.b m ⊓ (w022620 y R).v663963 (w194193 (w004295 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b m ⊓ ⨅ i : Fin (w517310 P).card,
        (w520714 P 𝔟 y R ((w517310 P).equivFin.symm i).1).v663963
          (w194193 (w004295 ((w517310 P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.w884336 P _).symm.le.trans (w322504.w168669 ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((w516638 P h).2.2.2 m))
    (le_iInf fun i => w557440 P y R m _)

theorem w986677 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (w517310 P).card, w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).w324956
        (w004295 ((w517310 P).equivFin.symm i).1) (2 * R) ⊓ w520714 P 𝔟 y R ((w517310 P).equivFin.symm i).1) =
      (w692982 P 𝔟).w625229 (w004295 OnePoint.infty) (A.w420401 P y) R + R * 𝔟.v857391 +
        ∑ v : ZMod P, (2 * R * 𝔟.v857391 - v121985 P 𝔟 v (2 * R)) := by
  rw [w128224 (w517310 P) (fun s => w322504.w553964 (M := (A.res P).M)
    ((w692982 P 𝔟).w324956 (w004295 s) (2 * R) ⊓ w520714 P 𝔟 y R s)), w593431]
  congr 1
  · unfold w520714
    rw [ite_eq_left rfl, w657597.w625229, (w516638 P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold w520714
    rw [ite_eq_right (w130039 P v)]
    change w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).w324956 (w004295 (w155892 P v)) (2 * R) ⊓ w331390 P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (w910015 P h v (2 * R)), v121985]
    push_cast
    ring

theorem w729180 (R : ℕ) : ∑ _i : Fin (w517310 P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [w128224 (w517310 P) (fun _ => 2 * R), w593431, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem w693512 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (y : A.M.F) (R : ℕ) :
    𝔟.w625229 (w004295 OnePoint.infty) y R - 𝔟.v201174 + ∑ v : ZMod P, v121985 P 𝔟 v (2 * R) ≤
      (w692982 P 𝔟).w625229 (w004295 OnePoint.infty) (A.w420401 P y) R - (w692982 P 𝔟).v201174 := by
  obtain ⟨hfd, hrk, -, -⟩ := w516638 P h
  have w223737 : ∀ s : OnePoint ℚ, (w004295 s).det ≠ 0 := fun s => by rw [w554659]; exact one_ne_zero
  have w401108 : ∀ s : OnePoint (w637941 P), (w004295 s).det ≠ 0 := fun s => by rw [w554659]; exact one_ne_zero
  set w459039 : ℕ → ℝ := fun m => w322504.w553964 (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (w022620 y R).v663963 (w194193 (w004295 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with w203289
  set w367924 : ℕ → ℝ := fun m => w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b m ⊓ ⨅ i : Fin (w517310 P).card,
    (w520714 P 𝔟 y R ((w517310 P).equivFin.symm i).1).v663963
      (w194193 (w004295 ((w517310 P).equivFin.symm i).1) (2 * R) m)) with w392273
  have hQ := 𝔟.w363276 (k := 1) (fun _ => w004295 OnePoint.infty) (fun _ => w223737 _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => w022620 y R)
  have hK := (w692982 P 𝔟).w363276 (fun i => w004295 ((w517310 P).equivFin.symm i).1) (fun _ => w401108 _)
    (w357961.w080701.w404921 (w517310 P)) (fun _ => 2 * R)
    (fun i => w520714 P 𝔟 y R ((w517310 P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => w459039 (e + 2 * R) - w322504.w553964 (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (w322504.w553964 (M := A.M) (𝔟.w324956 (w004295 OnePoint.infty) (2 * R) ⊓ w022620 y R))) := by
    have h1 : Filter.Tendsto (fun e => w459039 (e + ∑ _v : Fin 1, 2 * R) - w322504.w553964 (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, w322504.w553964 (M := A.M) (𝔟.w324956 (w004295 OnePoint.infty) (2 * R) ⊓ w022620 y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have w216465 : ∑ _i : Fin (w517310 P).card, 2 * R = K' + 2 * R := w729180 P R
  have hK2 : Filter.Tendsto (fun e => w367924 (e + (K' + 2 * R)) - w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b e))
      Filter.atTop (nhds ((w692982 P 𝔟).w625229 (w004295 OnePoint.infty) (A.w420401 P y) R + R * 𝔟.v857391 +
        ∑ v : ZMod P, (2 * R * 𝔟.v857391 - v121985 P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => w367924 (e + ∑ _i : Fin (w517310 P).card, 2 * R) -
        w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (w517310 P).card, w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).w324956
          (w004295 ((w517310 P).equivFin.symm i).1) (2 * R) ⊓
            w520714 P 𝔟 y R ((w517310 P).equivFin.symm i).1))) := hK
    rw [w216465, w986677 P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.v840176.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.v857391 - w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b e))
      Filter.atTop (nhds (w692982 P 𝔟).v201174) := by
    have := hfd.v840176
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => w459039 (e + 2 * R) - w322504.w553964 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.v857391 - w322504.w553964 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.v857391 ≤
      (w367924 (e + (K' + 2 * R)) - w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.v857391 - w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : w459039 (e + (K' + 2 * R)) ≤ w367924 (e + (K' + 2 * R)) := by
      simp only [w203289, w392273, iInf_const]
      exact w079612 P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.v857391)) (hK2.sub hD) hle
  have hc : w322504.w553964 (M := A.M) (𝔟.w324956 (w004295 OnePoint.infty) (2 * R) ⊓ w022620 y R) =
      𝔟.w625229 (w004295 OnePoint.infty) y R + R * 𝔟.v857391 := by
    rw [w657597.w625229]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.v857391 - v121985 P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.v857391 - ∑ v : ZMod P, v121985 P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem w117539 {𝔟 : w657597 A.M} (h : 𝔟.w015542) {y : A.M.F} {R : ℕ} (hy : w327685 y R) (q : ℕ)
    {p : w637941 P × w637941 P} (hp : p ≠ 0) :
    𝔟.w625229 (w004295 OnePoint.infty) y R - 𝔟.v201174 + ∑ v : ZMod P, v121985 P 𝔟 v q ≤
      w530770 (w560912.v777704 ((w692982 P 𝔟).v892529 p)) (A.w420401 P y) := by
  obtain ⟨hfd, -, -, -⟩ := w516638 P h
  set R' := max R q with hR'
  have hyR : w327685 y R' := hy.mono (le_max_left _ _)
  have w275887 : w327685 (A.w420401 P y) R' := v746865.w267651 P hyR
  have w223737 : (w004295 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have w401108 : (w004295 (OnePoint.infty : OnePoint (w637941 P))).det ≠ 0 := by
    rw [w554659]; exact one_ne_zero
  have hc : 𝔟.w625229 (w004295 OnePoint.infty) y R = 𝔟.w625229 (w004295 OnePoint.infty) y R' := by
    rw [← w657597.w588048 w223737 𝔟 hy, w657597.w588048 w223737 𝔟 hyR]
  have w472461 : ∑ v : ZMod P, v121985 P 𝔟 v q ≤ ∑ v : ZMod P, v121985 P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => v289214 P h v (by omega)
  have key := w693512 P h y R'
  let D : v999155 (A.res P).M 1 :=
    { g := fun _ => w004295 OnePoint.infty
      det := fun _ => w401108
      w560302 := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.w420401 P y
      R := fun _ => R'
      int := fun _ => w275887 }
  have hD := D.w597048 hfd hp
  rw [w781495 D p hp] at hD
  have w795580 : D.w850399 (w692982 P 𝔟) =
      (w692982 P 𝔟).w625229 (w004295 OnePoint.infty) (A.w420401 P y) R' - (w692982 P 𝔟).v201174 := by
    simp [v999155.w850399, D]
  rw [w795580] at hD
  linarith

end w883580
