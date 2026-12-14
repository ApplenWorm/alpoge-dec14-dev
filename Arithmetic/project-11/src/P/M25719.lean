import P.M70909

noncomputable section

namespace w403962.w487073.v801307

open w357961 w357961.w560388.w846893 MvPolynomial

def w243271 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    w759676.w330045 K n ι :=
  (w317477 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem w519453 {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : w243271 p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end w403962.w487073.v801307
