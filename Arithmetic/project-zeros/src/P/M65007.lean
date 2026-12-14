module

public import P.M16091
public import P.M13521
public import P.M42848
public import P.M89178
public import P.M26407
public import P.M68071

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w998294

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w928424 (x x' : w.A.M.F) : w225675 x ≤ dist x x' + w225675 x' := by
  rw [← w648824.w184827.w349651 x, ← w648824.w184827.w349651 x']
  exact dist_triangle _ _ _

theorem w624142 {Γ : Type} [Fintype Γ] (X : w131897 → Γ) (hX : w369767 X) :
    w225675 (v036057 w.A.tow058570 (1 / 2) ((1 / 2 : ℝ≥0) • w851296 w.A.tow058570 X)) ≤ 0 := by
  have key := v193216.w467935.w134492 (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (v665726 : w889322 w Γ) X hX
  have e1 : (w145985 (1 / 2) (w062687 (1 / 2) id (v665726 : w889322 w Γ))).Y X =
      v036057 w.A.tow058570 (1 / 2) ((1 / 2 : ℝ≥0) • w851296 w.A.tow058570 X) := by
    show v036057 w.A.tow058570 (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • w851296 w.A.tow058570 fun o => id (X o)) = _
    rw [w357961.w903466.w305512]
    rfl
  have e2 : w225675 ((w062687 (1 / 2 - 1 / 2) id (v665726 : w889322 w Γ)).Y X) ≤ 0 := by
    show w225675 ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • w851296 w.A.tow058570 fun o => id (X o)) ≤ 0
    rw [w357961.w903466.w305512, tsub_self, w889675]
    simp
  rw [e1] at key
  have h3 := w928424 (v036057 w.A.tow058570 (1 / 2) ((1 / 2 : ℝ≥0) • w851296 w.A.tow058570 X))
    ((w062687 (1 / 2 - 1 / 2) id (v665726 : w889322 w Γ)).Y X)
  linarith

theorem w983359 (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : w369767 V) :
    w225675 ((w648824.w581646 (1 / 2) q' (v665726 : w889322 w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : w369767 (v908891 (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨w512847, hX', hI⟩ := w250976.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).2) with hu
  have hfix : v050344 (fun o => (V o).2) u := by
    have h := w451044 (1 / 2) id (v665726 : w889322 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [v665726, w357961.w903466.w305512, id] using h
  have w850081 : u.v463997 = 0 := by
    have h := w639029 (1 / 2) id (v665726 : w889322 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [v665726, w357961.w903466.w305512, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have w237077 : (v815277 2 Prod.fst Prod.snd (w607383 (1 / 2) q' (v665726 : w889322 w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    w725601 2 hinj _ V hV hI (w648824.w662499.w918122 _) hfix w133885 w850081 rfl
  have w469651 : (w648824.w581646 (1 / 2) q' (v665726 : w889322 w (∀ α, ZMod (q α)))).Y V =
      v036057 w.A.tow058570 (1 / 2) ((1 / 2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ u) := by
    show v036057 w.A.tow058570 (1 / 2) ((v815277 2 Prod.fst Prod.snd
      (w607383 (1 / 2) q' (v665726 : w889322 w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • w851296 w.A.tow058570 fun o => (V o).1) = _
    rw [w237077, w357961.w903466.w305512, w357961.w903466.w661912]
  rw [w469651, w051627 w512847 hI hfix le_rfl, tsub_self]
  refine (w648824.w662499.w342624 _ _).trans ?_
  rw [w889675]
  have := w624142 (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem w594035 (y : w889322 w (∀ α, ZMod (q α))) : w117493 (w648824.w581646 (1 / 2) q' y) ≤ w117493 y := by
  by_cases hex : ∃ V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), w369767 V
  · obtain ⟨V, hV⟩ := hex
    have hN : w623087 y (v665726 : w889322 w (∀ α, ZMod (q α))) (w117493 y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ w117493 y
      rw [w648824.w184827.w349651, w865476 y X hX]
    have hS := w648824.w623087.w581646 (1 / 2) (q' := q') hN V hV
    rw [w865476 _ V hV]
    have h1 := w928424 ((w648824.w581646 (1 / 2) q' y).Y V)
      ((w648824.w581646 (1 / 2) q' (v665726 : w889322 w (∀ α, ZMod (q α)))).Y V)
    have h2 := w983359 (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : w117493 (w648824.w581646 (1 / 2) q' y) = 0 := by
      unfold w117493
      rw [dif_neg hex]
    have h1 : 0 ≤ w117493 y := by
      unfold w117493
      split_ifs
      · exact w603083 _
      · exact le_rfl
    rw [h0]
    exact h1

end w920300.v599355.w998294
