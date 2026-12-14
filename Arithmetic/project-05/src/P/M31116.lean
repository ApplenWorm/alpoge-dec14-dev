import P.M42243

namespace w439130.v861911.v633830
open MvPolynomial w313156

namespace w181246

theorem w358252 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : v721114 β m G) : v721114 β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem w669911 {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : v750023 β x n} {v : τ → τ → F} (w573381 : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(w573381 s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(w573381 s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end w181246

open w181246 in
theorem w071538 : w181246 := by
  intro hAdd w875132 τ F _ _ _ _ β x N E S v H w573381 hH hHs w559697 hx
  obtain ⟨H', s, hs, w211270, w004266, hx', hd, hbase⟩ := w875132 τ F β x E H hH hHs hx
  have w599326 : s ∉ S.D := w559697 s hs
  refine ⟨s, w599326, hAdd τ F β x N _ S v H' s w573381 (Nat.le_add_right _ _) (w358252 (Nat.le_add_left _ _) w004266) hx'
    w599326 ?_ hbase⟩
  rw [w669911 w573381 w599326 fun l hl => w559697 l (w211270 hl)]
  exact hd

end w439130.v861911.v633830
