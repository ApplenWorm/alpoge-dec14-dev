module

public import P.M37435

@[expose] public section

noncomputable section

namespace w920300.v307400.w298540

open w883580 w357961 w357961.w080701 w903466 w904492 w883580.w642899

open Classical in
theorem w298529 (w : w883580.w178017) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (w281531 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ w530770 (v812354 (P : ℕ) (insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) w281531)
    (z : OnePoint (w637941 P) → (w.A.res P).M.F) {δ δ' : ℝ}
    (hz : ∀ v, dist (z (w332670 P ν v)) ((w.core P).v133105 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (hzi : dist (z OnePoint.infty) ((w.core P).v133105 (zc OnePoint.infty)) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).v133105 w281531) ≤ δ') :
    b - ((k + 1) * δ * w225675 y + δ' * ∑ v ∈ insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), w225675 (zc v)) ≤
      w530770 (w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P ν))) z
        ((s : w637941 P) : OnePoint (w637941 P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) := insert OnePoint.infty
    (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) with w517777
  set w990750 : Finset (OnePoint (w637941 P)) := insert OnePoint.infty (Finset.univ.image (w332670 P ν)) with w624311
  set r := w357961.w080701.v343061 (P : ℕ) (K := w637941 P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have w923854 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = w332670 P ν v := fun v => by
    rw [hr, w020703]; rfl
  have w800914 : r OnePoint.infty = OnePoint.infty := by rw [hr]; simp [w357961.w080701.v343061]
  have hC : C.map r = w990750 := by
    rw [w517777, w624311, Finset.map_insert, w800914, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (w637941 P) → (w.A.res P).M.F := fun t => (w.core P).v133105 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : w637941 P) : OnePoint (w637941 P)) := by
    rw [hr, w020703]
  have e1 : w530770 (v812354 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) w281531 =
      w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ((w.core P).v133105 w281531) := by
    rw [v001542.w278444 w P C zc _ w281531, hC, hs]
  have w522544 : 0 ≤ δ := dist_nonneg.trans hzi
  have w604623 : 0 ≤ δ' := dist_nonneg.trans hy
  have w925635 : ∀ t ∈ w990750, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [w624311, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨v, -, rfl⟩
    · have : z' OnePoint.infty = (w.core P).v133105 (zc OnePoint.infty) := by
        rw [hz', ← w800914]; beta_reduce; rw [hinv]
      rw [this]; exact hzi
    · have : z' (w332670 P ν v) = (w.core P).v133105 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
        rw [hz', ← w923854 v]; beta_reduce; rw [hinv]
      rw [this]; exact hz v
  have hcard : (w990750.card : ℝ) ≤ k + 1 := by
    have h1 : w990750.card ≤ (Finset.univ.image (w332670 P ν)).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.image (w332670 P ν)).card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := w332670 P ν)
    exact_mod_cast (h1.trans (by omega))
  have hlip : dist (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P)))
      (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ≤ (k + 1) * δ := by
    refine (w228926 _ _ _ _ _).trans ?_
    calc ∑ t ∈ w990750, dist (z t) (z' t) ≤ ∑ _t ∈ w990750, δ := Finset.sum_le_sum w925635
      _ = w990750.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k + 1) * δ := mul_le_mul_of_nonneg_right hcard w522544
  have hn' : w225675 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ≤ ∑ v ∈ C, w225675 (zc v) := by
    refine (w575052 _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show w225675 ((w.core P).v133105 (zc (Function.invFun r (r v)))) = w225675 (zc v)
    rw [hinv]
    exact (Core.w870966 (w.core P) (zc v) (zc v)).2
  have m1 := w366186 y (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P)))
    (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P)))
  have w066881 := w366186 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) y ((w.core P).v133105 w281531)
  rw [w044525 y, w044525 y] at m1
  have a1 := neg_abs_le (w530770 (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P))) y -
    w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) y)
  have a2 := neg_abs_le (w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) y -
    w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ((w.core P).v133105 w281531))
  have hny := w603083 y
  have w747348 : w225675 y * dist (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P)))
      (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ≤ w225675 y * ((k + 1) * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have w583709 : w225675 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) * dist y ((w.core P).v133105 w281531) ≤
      (∑ v ∈ C, w225675 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((w603083 _).trans hn')
  rw [e1] at hwit
  nlinarith

end w920300.v307400.w298540
