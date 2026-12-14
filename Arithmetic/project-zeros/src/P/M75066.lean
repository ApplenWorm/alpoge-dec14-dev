module
public import P.M28128
public import P.M65160
public import P.M08298
public import P.M81307
public import P.M06101
public import P.M05742
public import P.M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

theorem w385751 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → w325693 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v)
    (hhi : ∀ b j μ, μ ∉ w118222 (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : w131897 → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) (s : v617641) :
    dist (v812354 p N (fun v => w381257 Finset.univ fun b =>
        w497057 S n ((L b).a • w631223 r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.v500975 p))
      (w381257 Finset.univ fun b => w497057 S n (w186447 r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (w739605 p r n) := by
  classical
  have hX : ∀ b, w192414 n ((L b).a • w631223 r (L b).b (L b).c) := fun b => by
    have hb : w883580.w849085 n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).w118035
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).w795644.trans hm')⟩
    have hc : w883580.w849085 n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).w510227
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).w795644.trans hm')⟩
    exact w920300.v493898.w141530.w827942 (L b).a hb hc
  have w051239 : ∀ b, w369767 (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact w920300.v477383.w723595 (w920300.v307400.w567058.w276165 φ hφ) E hE
  have w952469 := ((w834876 (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (v812354 p N (fun v => (l.map fun b =>
          w497057 S n ((L b).a • w631223 r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.v500975 p))
        ((l.map fun b => w497057 S n (w186447 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (w739605 p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [w357961.w080701.w714229.w971349, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : w131897 → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have w185141 : ∀ β ∈ l, ∀ v, v050344 Z' (w497057 S n ((L β).a • w631223 r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have w713276 : β ≠ b := fun h => hbl (h ▸ hβ)
        refine v050344.mono (w119199 S (hX β) (w051239 β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', w713276] using this
      have w424023 : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', v050344 Z' (g β)) →
          v050344 Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => w834850 g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [w497732, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        w497057 S n ((L β).a • w631223 r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have w043907 : ∀ v ∈ N, v050344 Z' (y v) := fun v _ => w424023 l _ fun β hβ => w185141 β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := w883580.w645911 w952469
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (w883580.w873154 0 (w952469.1 x)).symm
            · simp only [hx, if_false]
              exact w883580.w873154 0 (w952469.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := w379030 S hW hn hp hrp (L b) hN ℓ hℓ w043907 (w051239 b) hind (hhi b) s
      have w110546 : dist (w474316 S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (w497057 S n (w186447 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ v812354 p N y (s.v500975 p)) ≤
          Real.sqrt (w739605 p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have w469865 : dist (w497057 S n (w186447 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ v812354 p N y (s.v500975 p))
          (w497057 S n (w186447 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => w497057 S n (w186447 r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (w739605 p r n) := by
        refine (w933315 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (w474316 S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (w497057 S n (w186447 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => w497057 S n (w186447 r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (w739605 p r n)
      calc _ ≤ Real.sqrt (w739605 p r n) + (l.length : ℝ) * Real.sqrt (w739605 p r n) :=
            (dist_triangle _ _ _).trans (add_le_add w110546 w469865)
        _ = ((b :: l).length : ℝ) * Real.sqrt (w739605 p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end w920300.v468098.w210008
