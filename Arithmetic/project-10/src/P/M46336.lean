module

public import P.M96125
public import P.M59440
public import P.M35793
public import P.M50799
public import P.M61252
public import P.M20553
public import P.M29513
public import P.M14485
public import P.M03740
public import P.M66413
public import P.M03267
public import P.M40146
public import P.M09950
public import P.M89534
public import P.M20328
public import P.M23231
public import P.M30798
public import P.M81084
public import P.M10480
public import P.M84963
public import P.M74872
public import P.M28814
public import P.M87223
public import P.M22013
public import P.M20394
public import P.M90474
public import P.M28178
public import P.M72176

public section

namespace w387988.w304991

open w351061

theorem w004115 : w141590 :=
  w339882 w238775 w009859
    w467612 w541168 w830831 w977945
    w827495 w131060

theorem w914034 : w396480 :=
  w814329 w004115 w977945 w642107
    w430922 w320569

theorem w865913 : w845021 :=
  w080905 w004115 w914034
    w973869 w316835

theorem w567067 : w684755 :=
  w958756 w004115 w669915
    w011039 w506068 w778005 w191527
    w288282 w302789 w172647
    w717071 w932246 w573445

theorem w217801 : w875053 :=
  w761898 w004115

theorem w395493 : w504924 :=
  w297872 w914034

theorem w935664 : w948316 := w622761 w865913

theorem w632535 : w334676 := w177206 w567067

theorem w219750 : w447600 := w207984

theorem w628807 (hA : w553820)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ w381151 C) :
    (∃ D, Computable D ∧ w711870 D) ∧ (∃ D, Computable D ∧ w828967 D) ∧
      (∃ D, Computable D ∧ w921248 D) ∧ (∃ D, Computable D ∧ w720051 D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := w219750 K C hK hC
  exact ⟨⟨_, h₁, w004115 K C hK' hC'⟩,
    ⟨_, h₂, w914034 K C hK' hC'⟩, ⟨_, h₃, w865913 K C hK' hC'⟩,
    ⟨_, h₄, w567067 K C hK' hC'⟩⟩

theorem w234846 (h : w542710) : w705132 := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, w305885 hε hC⟩

theorem w277461 (C : ℕ → ℕ) (h : w711870 C) :
    w043280 fun n => max (C n) 2 := fun n => by
  simpa using w305885 (by positivity) (h n)

theorem w632607 (h : w208336) : w705132 := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, w252606 hC⟩

theorem w706734 (hC : w083737) : w542710 ↔ w705132 :=
  ⟨w234846, fun hA => w217801 hA hC⟩

theorem w541443 (hC : w083737) : w208336 ↔ w705132 :=
  ⟨w632607, fun hA => w935664 hA hC⟩

theorem w820880 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < w521684 σ ∧ w521684 σ ≤ 1 :=
  ⟨(w669915 σ hσ).2.1, (w669915 σ hσ).2.2.1⟩

theorem w641429 : w010998 :=
  w717071 w669915 w011039
    (w288282 w506068 w778005 w191527)
    w191527 w302789 w172647

theorem w351565 : w563031 := w642107 w977945

end w387988.w304991
