module
public import P.M66300
public import P.M93453
public import P.M82448

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

def w119141.w441915 (s : w119141) : ℕ := 4 * s.σ.w095456 ^ 2

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) (A B : s.σ.Γ)

def w975593 (_C : w433795 la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  w816767 e (la B) j / w816767 e (la A) 0

def w167766 : X.K := C.w975593 A B 0 ^ s.σ.w095456 * C.v969489 B

abbrev w739387 : X.F[X] := w650994 s.σ.w095456 (C.G A)

abbrev w791278 : X.F[X][Y] := (C.v761929 (.inl A)).v167555 (C.w167766 A B)

abbrev w829919 : X.F := (((C.w791278 A B).coeff 0).coeff (s.σ.w095456 * s.σ.w095456))⁻¹

abbrev w778860 : X.F[X] := Polynomial.C (C.w829919 A B) * (C.w791278 A B).coeff 0

structure w169129 (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.w095456
  eq : aevalAeval (C.w940468 A) (C.w225255 A) N = u

structure w542772 (P : w001041 X.F) : Prop where
  num : C.w169129 A P.num (C.w975593 A B 1 * C.v969489 A)
  den : C.w169129 A P.den (C.w975593 A B 0 * C.v969489 A)
  n_eq : P.n = C.w739387 A ^ s.w441915
  nonzero : w974128 P.w144115 P.w517729 P.n
  polar : C.w169129 A P.w826713 (aeval (C.w940468 A) P.n / C.v969489 A ^ s.σ.w095456)
  eqn : P.χ = C.w791278 A B
  lcInv : P.lcInv = C.w829919 A B
  wronskian : C.w169129 A P.w294514 (aeval (C.w940468 A) (P.n * P.w474787 ^ s.w441915) /
    aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.w474787 ^ s.w441915).degree
  w096180 : P.w474787 ^ s.w441915 ∣ 1 - P.a * P.n

structure w581733 {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : w829881 (s.σ.w095456 * s.σ.w095456) (C.w778860 A B)
  coprime : ∃ m n : (X.place l hl).reduction.w946951[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.v911682) = (C.w778860 A B).map (algebraMap X.F X.v911682) ∧
    n.map (algebraMap _ X.v911682) = (C.w739387 A).map (algebraMap X.F X.v911682)
  w237097 : ∀ j, algebraMap X.K X.L (C.w975593 A B j) ∈ (X.place l hl).reduction.W
  w575264 : (X.place l hl).reduction.v055553 (algebraMap X.K X.L (C.w975593 A B 0)) = 1
  w747199 :
    (X.place l hl).reduction.v055553 (algebraMap X.K X.L (w093574 X.F (C.w940468 A) (C.w940468 B))) = 1

end w433795

end w439130.w250134
