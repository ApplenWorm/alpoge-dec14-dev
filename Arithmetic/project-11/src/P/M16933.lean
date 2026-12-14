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
  refine w209440.w994660 (fun hno => hlt.not_ge ?_) hG
  simpa only [v412880.w153851, G.v866139 (i 2) (i 3)] using hno.w282220 (i 0) (i 1) (i 2) (i 3)

noncomputable def w246940 (l : Fin 2 × Bool) : v297605 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem w934730 (b : Bool) : w246940 (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [w246940]

private theorem w722123 (b : Bool) : w246940 (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [w246940]

private theorem w632436 : Function.Injective w246940 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [w246940])

private theorem w825429 (l : Fin 2 × Bool) : 1 < ‖w246940 l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (w246940 l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [w246940]

private theorem w447927 (b c : Bool) : dist (w246940 (1, b)) (w246940 (0, c)) ^ 2 = 128 := by
  rw [w934730, w722123, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem w738107 (i : Fin 3) : w246940 (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → v297605) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [w246940]

private theorem w600107 (l : Fin 2 × Bool) : ‖w246940 l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := w209440.w493898 0 (-3) 0 0
  rw [show (!₂[0, 0] : v297605) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem w795098 {Λ Q : Type} (pos : Λ → v297605) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = w246940 l)
    (G : w615083 Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (w456419 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.v974137 O → F'.v974137 O) ∧ F'.w735106 ∧ ∀ (x : w048932 Λ) (N : ℝ), x.w185712 N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => w632436 (by rw [← he, ← he, h])
  have w910240 : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← w447927 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.w147118 ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.v866139] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, w197245, w752278⟩ := w209440.w473398 G _ _ _ _ hδ hδ1 (w910240 true false) (w910240 true true)
    (w910240 false false) (w910240 false true) hs
  obtain ⟨F', w203289, w392273, w896231⟩ := G.w773758 _ _ _ r θ hr hθ hab hq w197245 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', w392273, w203289, fun x N hN hx => ?_⟩
  choose l hl w239942 w159769 using fun v => w209440.w347074 _ (hx v)
  have h1 := w896231 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, w239942 v⟩) fun v => by
    refine (w209440.w191559 (R := 12) (hl v) (w239942 v) w752278 (fun _ => G.w147118 ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [w159769, ← w738107, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (w825429 (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [w159769, ← w738107, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (w600107 _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.w596918 (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.w749239, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← w159769]
  exact w209440.w833100 (hl v) (w239942 v) w752278

theorem v209279 (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → v297605) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = w246940 l) → ∀ (O : w724855) (G : v412880 Λ), G.v974137 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.v974137 O ∧ F'.w735106 ∧ ∀ (x : w048932 Λ) (N : ℝ), x.w185712 N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, w174466⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.w696864 hG
  simp only [v412880.w153851] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := w795098 pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end w357961
