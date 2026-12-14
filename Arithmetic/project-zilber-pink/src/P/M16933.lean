module

public import P.M63361
public import P.M73617
import P.M19399
import P.M76207

@[expose] public section

open Finset Filter Topology

namespace w357961

theorem w219943.w284285 {O : w724855} (h : w219943 O) : w303269 O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.w696864 hF
  by_cases hn : w209440.w172597 G
  · simp only [v412880.w153851] at hlt
    exact absurd (hn.w282220 (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact w209440.w994660 hn hG

noncomputable def w246940 (l : Fin 2 × Bool) : v297605 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem w632436 : Function.Injective w246940 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [w246940]

private theorem w026428 (l : Fin 2 × Bool) : 1 < ‖w246940 l‖ ∧ ‖w246940 l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [w246940, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem w447927 (b c : Bool) :
    dist (w246940 (1, b)) (w246940 (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [w246940, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem w738107 (i : Fin 3) :
    w246940 (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → v297605) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [w246940]

private theorem w795098 {Λ Q : Type} (pos : Λ → v297605) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = w246940 l) (G : w615083 Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (w456419 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.v974137 O → F'.v974137 O) ∧ F'.w735106 ∧ ∀ (x : w048932 Λ) (N : ℝ), x.w185712 N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    w632436 (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← w447927 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.w147118 _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.v866139 (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, w197245, w337904⟩ := w209440.w473398 G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', w890649, w096776, hF'⟩ :=
    G.w773758 _ _ _ r θ hr hθ hab hq w197245 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', w096776, w890649, fun x N hN hx => ?_⟩
  choose l w308160 w239942 w159769 using fun v => w209440.w347074 (pos (x.y v)) (hx v)
  have w713276 : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(w026428 (i, c)).1]
  refine (F'.w596918 (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨w308160 v, w239942 v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.w749239, Function.comp_apply, eq_sub_of_add_eq (w159769 v).symm, dist_sub_right]
    exact w209440.w833100 (w308160 v) (w239942 v) w337904
  · refine (w209440.w191559 (w308160 v) (w239942 v) w337904 (R := 1 + 11) (fun i => G.w147118 _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [w159769 v, ← w738107 i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => w713276 v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (w026428 _).2)

theorem v209279 (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → v297605)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = w246940 l) → ∀ (O : w724855) (G : v412880 Λ), G.v974137 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.v974137 O ∧ F'.w735106 ∧ ∀ (x : w048932 Λ) (N : ℝ), x.w185712 N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, w522544, hδ1, w407098, w456419⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.w696864 hG
  obtain ⟨F', w096776, w890649, hF'⟩ := w795098 pos e he G' ι w522544 hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [v412880.w153851] using hd) (by simpa only [v412880.w153851] using hs)
  refine ⟨F', w096776 O hG', w890649, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have w595136 : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right w407098 w595136]

end w357961
