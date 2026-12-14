import P.M84806

namespace w595962.v240081.w895648

open w242173.K w123946 w807688

abbrev w439494 (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ w529675 (Fin g) 4

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))}

noncomputable def w802733 (Z : w890608 c u k) (a : V (Fin g)) : w439494 g m → ℂ :=
  Sum.elim (fun p => Z.v586606 p.1 a * Z.v586606 p.2 a ^ 63) (v821038 4 Z.Ω (4 • a))

end w595962.v240081.w895648
