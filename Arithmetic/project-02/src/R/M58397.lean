import Mathlib
import R.M47406
import R.M43716
import R.M66304
import R.M53536
import R.M28711
import R.M68617
import R.M86799
import R.M86160
import R.M97060
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w073572 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ w382548 k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.w876678]

private theorem w700145 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.w790410
  infer_instance

def w624375.w268382 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (V : U.toScheme.Opens) : w624375 (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  w876678 := w073572 c V
  w790410 := w700145 c V

@[simp]
theorem w624375.w547834 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (V : U.toScheme.Opens) :
    (c.w268382 V).map = V.ι ≫ c.map := rfl

theorem w624375.w928003 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    w360251 (c.w230504 T) V = (c.w268382 V).w230504 T := by
  simp only [w830706, w624375.w165618, w624375.w547834,
    Scheme.IdealSheafData.comap_comp]

theorem w624375.w917548 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.w230504 T).ideal ⟨V, hV⟩ = Ideal.span ((c.w268382 V).v724479 '' ↑T) := by
  exact w624375.w301477 (c.w268382 V) hV (c.w230504 T) T
    (c.w928003 V T)

theorem w624375.w522956 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.w230504 {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.w268382 V).v724479 i} := by
  rw [c.w917548 hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem w624375.w113679 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (w222195 (c.w230504 {s})
      (c.w230504 {j} * c.w230504 {s}))] :
    v243604 (c.w230504 {s}) (c.w230504 {j} * c.w230504 {s}) = c.w230504 {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (v243604 (c.w230504 {s}) (c.w230504 {j} * c.w230504 {s})).ideal V =
        (c.w230504 {j}).ideal V := by
    intro V
    have ht : (c.w230504 {s}).ideal V = Ideal.span {(c.w268382 V.1).v724479 s} :=
      c.w522956 V.2 s
    have hu : (c.w230504 {j}).ideal V = Ideal.span {(c.w268382 V.1).v724479 j} :=
      c.w522956 V.2 j
    have w697923 : (c.w230504 {j} * c.w230504 {s}).ideal V =
        Ideal.span {(c.w268382 V.1).v724479 s} * (c.w230504 {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have w513829 : ∀ g : Γ(U.toScheme, V.1),
        (c.w268382 V.1).v724479 s * g ∈ (c.w230504 {j}).ideal V →
          g ∈ (c.w230504 {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact w562000 V.2 (c.w268382 V.1) hjs g hg
    exact w158619 _ _ V _ ht _ w697923 w513829
  exact Scheme.IdealSheafData.ext (funext key)

theorem w624375.w868566 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m) (s : Fin m)
    [QuasiCompact (w222195 (c.w230504 {s}) (c.w230504 {s}))] :
    v243604 (c.w230504 {s}) (c.w230504 {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (v243604 (c.w230504 {s}) (c.w230504 {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.w230504 {s}).ideal V = Ideal.span {(c.w268382 V.1).v724479 s} :=
      c.w522956 V.2 s
    exact w020643 (c.w230504 {s}) (c.w230504 {s}) V
      ((c.w268382 V.1).v724479 s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem w030578 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : w624375 p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.v724479 s ^ n * x ∈ Ideal.span {c.v724479 j} → x ∈ Ideal.span {c.v724479 j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine w562000 hU c hjs x (ih (c.v724479 s * x) ?_)
      have h : c.v724479 s ^ n * (c.v724479 s * x) = c.v724479 s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem w624375.w896561 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (w222195 (c.w230504 {s}) (c.w230504 {j}))] :
    v243604 (c.w230504 {s}) (c.w230504 {j}) = c.w230504 {j} := by
  ext V f
  have hVs : (c.w230504 {s}).ideal V = Ideal.span {(c.w268382 V.1).v724479 s} :=
    c.w522956 V.2 s
  have w026434 : (c.w230504 {j}).ideal V = Ideal.span {(c.w268382 V.1).v724479 j} :=
    c.w522956 V.2 j
  rw [w535150 (c.w230504 {s}) (c.w230504 {j}) V
      ((c.w268382 V.1).v724479 s) hVs f, w026434]
  constructor
  · rintro ⟨n, hn⟩
    exact w030578 V.2 (c.w268382 V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace w248731

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}

theorem w188167 (B : w248731 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : w360251 D U = c.w230504 {j}) :
    w360251 (w138317 π Z D) B.domain = B.w667821.w230504 {j} := by
  have w611706 : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (w547425 π Z D))
  have hE : w360251 (Z.comap π) B.domain = B.w667821.w230504 {s} := by
    have h := B.w040769 Z hs w512847
    rwa [w319826] at h
  have w058356 : w360251 (D.comap π) B.domain =
      B.w667821.w230504 {j} * B.w667821.w230504 {s} :=
    B.w655632 D j hj hjs hD
  have hq := w098234 (Z.comap π) (D.comap π) B.domain
  rw [hE, w058356] at hq
  have := hq
  rw [w024923, w382699 (Z.comap π) (D.comap π) B.domain,
    hE, w058356]
  exact B.w667821.w113679 j s hjs

theorem w411354 (B : w248731 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (hD : w360251 D U = c.w230504 {s}) :
    w360251 (w138317 π Z D) B.domain = ⊤ := by
  have w611706 : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (w547425 π Z D))
  have hE : w360251 (Z.comap π) B.domain = B.w667821.w230504 {s} := by
    have h := B.w040769 Z hs w512847
    rwa [w319826] at h
  have w058356 : w360251 (D.comap π) B.domain = B.w667821.w230504 {s} :=
    B.w931822 D hD
  have hq := w098234 (Z.comap π) (D.comap π) B.domain
  rw [hE, w058356] at hq
  have := hq
  rw [w024923, w382699 (Z.comap π) (D.comap π) B.domain,
    hE, w058356]
  exact B.w667821.w868566 s

theorem w582536 (B : w248731 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (j : Fin m) (hj : j ∉ S)
    (hD : w360251 D U = c.w230504 {j}) :
    w360251 (w138317 π Z D) B.domain = B.w667821.w230504 {j} := by
  have w611706 : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (w547425 π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : w360251 (Z.comap π) B.domain = B.w667821.w230504 {s} := by
    have h := B.w040769 Z hs w512847
    rwa [w319826] at h
  have w058356 : w360251 (D.comap π) B.domain = B.w667821.w230504 {j} :=
    B.w558462 D j hj hD
  have hq := w098234 (Z.comap π) (D.comap π) B.domain
  rw [hE, w058356] at hq
  have := hq
  rw [w024923, w382699 (Z.comap π) (D.comap π) B.domain,
    hE, w058356]
  exact B.w667821.w896561 j s hjs

theorem w841122 (B : w248731 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (j : Fin m) (hD : w360251 D U = c.w230504 {j}) :
    w360251 (w138317 π Z D) B.domain =
      if j = s then ⊤ else B.w667821.w230504 {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : w360251 D U = c.w230504 {s} := by rw [hD, hj]
    exact B.w411354 Z D hs w512847 hD'
  · rw [if_neg hj]
    by_cases w839087 : j ∈ S
    · exact B.w188167 Z D hs w512847 j w839087 hj hD
    · exact B.w582536 Z D hs w512847 j w839087 hD

theorem w931185 (B : w248731 π c S s)
    (Z D : X.IdealSheafData) (hD : w360251 D U = ⊤) :
    w360251 (w138317 π Z D) B.domain = ⊤ := by
  have h1 : w360251 (D.comap π) B.domain = ⊤ := B.w898461 D hD
  have h2 : D.comap π ≤ w138317 π Z D := w828430 π Z D
  have h3 : w360251 (D.comap π) B.domain ≤
      w360251 (w138317 π Z D) B.domain := by
    rw [w830706, w830706]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end w248731

end w947660

end
