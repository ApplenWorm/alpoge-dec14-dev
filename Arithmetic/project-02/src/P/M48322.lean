import P.M78562

noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044)

def w327954 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : v608917 p), ∃ t : ℕ → w702044 p,
  (p : v608917 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (t c)

end w439130.w906888.w565755
