import P.M42243

namespace w439130.v861911.v633830
open MvPolynomial

namespace w881712

theorem w462230 (e : ℕ → ℕ) (U j : ℕ) : w892801 e U (j + 1) = w609506 e (w892801 e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem w761025 (e : ℕ → ℕ) (U j : ℕ) : w892801 e U j ≤ w892801 e U (j + 1) := by
  rw [w462230]
  exact Nat.le_add_right _ _

theorem w509000 (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ w892801 e U j
  | 0 => le_rfl
  | j + 1 => (w509000 e U j).trans (w761025 e U j)

theorem w920146 {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : w313156.v721114 β n G) : w313156.v721114 β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end w881712

open w881712 in
theorem w061198 : w881712 := by
  intro hAdd w251088 τ F _ _ _ _ β x e U j S v ι ρ w573381 hcard hmax w740289 w579418
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra w713276
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s w573381 (w761025 e U j)
      (w920146 (w509000 e U (j + 1)) (w740289 i)) (w579418 i) hs w713276 (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, w878389, w708344⟩
    obtain ⟨s, hs, S', hS'⟩ := w251088 τ F β x _ _ S v H w573381 hH hHs w878389 w708344
    rw [w462230] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end w439130.v861911.v633830
