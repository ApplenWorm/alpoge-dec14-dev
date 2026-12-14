import P.M92743
import P.M39539

noncomputable section

namespace w439130.w680124

open MvPolynomial w439130.V.w052580 w439130.w772194

theorem w594576 {N : ℕ} {S S' : Set (v506607 N)} (hS : S' ⊆ S) (h : w450912 S) :
    w450912 S' :=
  fun f hf w296595 => h f hf fun z => hS (w296595 z)

theorem w877384 : w469704 := by
  intro w048444 w080602 k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := w824234.w331955.w991367 k y
  have hV : w502629 k (w824234.w331955.w023062 k hb).v777681 n :=
    ⟨_, (w824234.w331955.v831783 hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → w612203 k (w824234.w331955.w023062 k hb).v777681 n :=
    fun w143865 => w048444 k (w824234.w331955.w023062 k hb) n w143865 hV
      (w594576 (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (w824234.w331955.w928545 k y hf hfy)) hS)
  exact w080602.2 _ _ (w824234.w331955.v831783 hb).toRingEquiv (w080602.1 k _ n hV hG)

end w439130.w680124
