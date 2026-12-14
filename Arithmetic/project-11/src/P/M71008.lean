module
public import P.M57832
public import P.M36453

@[expose] public section

noncomputable section
namespace w357961.w560388

def w128737 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : w300491 (ZMod (p ^ n))) : w846893.w300491 p (Fin 7) K :=
  w846893.w664217 p K fun l => ((z l).val : ℤ)

def w124998 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    w667447 (w300491 (ZMod (p ^ n))) → Submodule K (w846893.w461399 p (w846893.w949607 n) K N)
  | .t z T θ => w846893.w181772 p (w846893.w949607 n) K N (w846893.w084218 (w846893.w949607 n) K (w128737 p K z) (w846893.w502878 T) (θ * N))
  | .c ω γ => w846893.w181772 p (w846893.w949607 n) K N (w846893.w240864 p (w846893.w949607 n) K (fun l => (ω l : ℝ)) (γ * N))

def w850890 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def w375464 : w453802 := fun p _ n N x y =>
  w850890 (x.eval (w124998 p (w080701.w702044 p) n N)) (y.eval (w124998 p (w080701.w702044 p) n N)) /
    Module.finrank (w080701.w702044 p) (w846893.w461399 p (w846893.w949607 n) (w080701.w702044 p) N)

end w357961.w560388
