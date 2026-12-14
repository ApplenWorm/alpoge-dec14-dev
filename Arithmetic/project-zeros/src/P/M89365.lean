module

public import P.M44948
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044)

def w327954 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : v608917 p), ∃ t : ℕ → w702044 p,
  (p : v608917 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (t c)

end w920300.w296662.w565755
