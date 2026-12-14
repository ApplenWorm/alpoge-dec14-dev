module
public import P.M14627

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem w622491 (hN : w647782 p) (hU : w317964 p) (hL : w186662 p) : w448165 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, w713276, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, w713276, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem w981863 (hB : w048226 p) (hT : w738273) (hTop : w914589 p)
    (hC : w145357 p K) (hH : w090059 p K) (hE : w412580 p K) (hLog : w739749 p K)
    (w512847 : w970494 p K) (hN : w647782 p) (hU : w317964 p) (hL : w186662 p)
    (w039145 : w129932 p) (hK : w959609 K) (hX : w048518 p K) (hA : w409890 p K) :
    w286904 p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog w512847 (w039145 (w622491 p hN hU hL)) hK hX

end w439130.w966260.v052606
