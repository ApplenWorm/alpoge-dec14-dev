import Mathlib
import R.M92452
import R.M09175
import R.M47406
import R.M43716
import R.M66304
import R.M53536
import R.M28711
import R.M40120
import R.M58397
import R.M09965
import R.M68617
import R.M86799
import R.M86160
import R.M73645
import R.M97060
import R.M04562
import R.M32175
import R.M33473
import R.M61815
import R.M97966
import R.M78106
import R.M26590
import R.M90830
import R.M29553
import R.M55916
import R.M17658
import R.M99909
import R.M80962
import R.M88869
import R.M19847
import R.M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

section w615009

variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]

def w719531 (A₁ : P₁.IdealSheafData) (m : ℕ) (H₁ : P₁.IdealSheafData) (x : P₁) : Prop :=
  ∃ U : P₁.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (w185976 A₁ m) (U : Set ↥P₁) ∧ w360251 H₁ U = ⊤) ∨
      (∃ (n : ℕ) (c : w624375 q U n) (j : Fin n),
        w360251 H₁ U = c.w230504 {j} ∧ w692866 k q A₁ m c j))

theorem w515142 (A₁ : P₁.IdealSheafData) (m : ℕ)
    (H₁ : P₁.IdealSheafData) :
    w636910 k q A₁ m H₁ ↔ ∀ x : P₁, w719531 k q A₁ m H₁ x :=
  Iff.rfl

end w615009

section Transport

private theorem w337206 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ V : Y.affineOpens, A.ideal V = B.ideal V) : A = B :=
  Scheme.IdealSheafData.ext (funext h)

private theorem w928597 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [w199821]
  intro x
  rw [w826513]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs

private theorem w105451 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [w199821]
  intro x
  rw [w826513]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem w347732 {X : Scheme.{u}} {I J : X.IdealSheafData}
    {U V : X.Opens} (hVU : V ≤ U) (h : w360251 I U ≤ w360251 J U) :
    w360251 I V ≤ w360251 J V := by
  have hI : ∀ K : X.IdealSheafData,
      w360251 K V = (w360251 K U).comap (X.homOfLE hVU) := by
    intro K
    rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
      Scheme.homOfLE_ι]
  rw [hI I, hI J]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem w672893 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (hqc : QuasiCompact (w222195 F T)) (hF : F = ⊤) :
    v243604 F T = T := by
  have := hqc
  refine w337206 (fun V => ?_)
  refine w785809 F T V 1 ?_ isUnit_one
  rw [hF]
  simp

private theorem w250721 {P P₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z H : P.IdealSheafData) [QuasiCompact (w547425 π Z H)] (V : P.Opens)
    (w465970 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤) :
    w360251 (w138317 π Z H) (π ⁻¹ᵁ V) = w360251 (H.comap π) (π ⁻¹ᵁ V) := by
  have hqc : QuasiCompact (w222195 (Z.comap ((π ⁻¹ᵁ V).ι ≫ π))
      (H.comap ((π ⁻¹ᵁ V).ι ≫ π))) := by
    rw [← w853414]
    exact w420422 π Z H (π ⁻¹ᵁ V)
  have w577065 : w138317 ((π ⁻¹ᵁ V).ι ≫ π) Z H = H.comap ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [w024923]
    exact w672893 _ _ hqc w465970
  rw [w446271 π Z H (π ⁻¹ᵁ V), w577065, w830706,
    Scheme.IdealSheafData.comap_comp]

private noncomputable def w012815 {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : w624375 p V n) [IsIso (π ∣_ V)] : w624375 (π ≫ p) (π ⁻¹ᵁ V) n where
  map := (π ∣_ V) ≫ c.map
  w876678 := by
    rw [Category.assoc, c.w876678, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  w790410 := by
    have := c.w790410
    infer_instance

private theorem w892968 {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : w624375 p V n) [IsIso (π ∣_ V)] (T : Finset (Fin n)) :
    (w012815 π c).w230504 T = (c.w230504 T).comap (π ∣_ V) := by
  rw [w624375.w165618, w624375.w165618]
  show (w774289 k n T).comap ((π ∣_ V) ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

private theorem w764522 {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : w636910 k p A μ H) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
      w360251 H U = ⊤ ∨ ∃ j, w360251 H U = c.w230504 {j} := by
  obtain ⟨U, hU, hxU, w869464⟩ := hH x
  rcases w869464 with ⟨-, htop⟩ | ⟨n, c, j, w107961, -⟩
  · obtain ⟨V, w899990, hxV, hVU, w440107, ⟨w246706⟩⟩ := w575558 p x U hxU
    exact ⟨V, hxV, w899990, w246706, Or.inl (w723250 H hVU htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, w107961⟩⟩

private theorem w583957 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]
    (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : w636910 k p A μ H) :
    w059955 p [H] := by
  rw [w992416]
  constructor
  · intro D hD
    simp only [List.mem_singleton] at hD
    subst hD
    exact w426211 D
      (fun x => w764522 p A μ D hH x)
  · intro x
    refine w418904 ?_
    obtain ⟨U, hxU, n, c, w869464⟩ := w764522 p A μ H hH x
    rcases w869464 with htop | ⟨j, hj⟩
    · refine ⟨U, hxU, n, c, (fun _ => none), ?_, ?_, ?_⟩
      · intro i _ i' _ t h1 _
        simp at h1
      · intro i hi _
        have w802658 : i = 0 := Nat.lt_one_iff.mp hi
        subst w802658
        simpa using htop
      · intro i _ t h
        simp at h
    · refine ⟨U, hxU, n, c, (fun i => match i with | 0 => some j | _ => none), ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        have e1 : i = 0 := Nat.lt_one_iff.mp hi
        have e2 : i' = 0 := Nat.lt_one_iff.mp hi'
        omega
      · intro i hi h
        have w802658 : i = 0 := Nat.lt_one_iff.mp hi
        subst w802658
        exact absurd (show (some j : Option (Fin n)) = none from h) (by simp)
      · intro i hi t h
        have w802658 : i = 0 := Nat.lt_one_iff.mp hi
        subst w802658
        have w268762 : j = t := Option.some.inj (show (some j : Option (Fin n)) = some t from h)
        subst w268762
        simpa using hj

theorem w497846 (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [AlgebraicGeometry.Smooth (π ≫ p)]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData)
    (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) :
    (w054139 k p A μ).comap π ≤
      w642662 π Z * w054139 k (π ≫ p) A₁ μ := by
  have hA1 : w419789 π Z A μ hπ hA = A₁ :=
    (w088102 π Z A μ hπ hA A₁ w592256).symm
  have h : (w636749 k p (μ - 1) A).comap π ≤
      w642662 π Z ^ (μ - (μ - 1)) *
        w636749 k (π ≫ p) (μ - 1) (w419789 π Z A μ hπ hA) :=
    w927839 k p π Z E w512847 hπ A μ hA (μ - 1)
      (Nat.sub_le μ 1)
  rw [hA1] at h
  have hμ1 : μ - (μ - 1) = 1 := by omega
  rw [hμ1, pow_one] at h
  rw [w716219, w716219]
  exact h

theorem w491926 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (w512847 : w537593 p Z E) (hπ : w718279 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ w185976 A₁ μ) :
    π.base y ∈ w185976 A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : w900427 A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [w699903, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have w462571 : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [w462571]
    exact w105451 _ _
  have w129952 : w642662 π Z * A₁ = w419789 π Z A (μ - 1) hπ hA' := by
    refine w088102 π Z A (μ - 1) hπ hA' _ ?_
    calc w642662 π Z ^ (μ - 1) * (w642662 π Z * A₁)
        = w642662 π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact w592256
  have h1 := w975638 k p π Z E w512847 hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← w129952] at h1
  have hle : w642662 π Z * A₁ ≤ A₁ := w928597 _ _
  have h2 : w900427 A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (w599721 hle y) h1
  rw [w699903, hsucc] at h2
  exact h2 hy

theorem w392148 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (w512847 : w537593 p Z E) (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ w185976 A μ) (H : P.IdealSheafData)
    (hH : w636910 k p A μ H) :
    H ≤ Z := by
  have h1 : (Z.support : Set ↥P) ⊆ (H.support : Set ↥P) :=
    hsupp.trans (hH.w151882 hμ)
  have h2 : (Z.support : Set ↥P) ⊆ w185976 H 1 := by
    intro x hx
    rw [w344998]
    exact h1 hx
  have h3 := w545916 p Z H E w512847 1 h2
  rwa [pow_one] at h3

theorem w054767 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (w512847 : w537593 p Z E) (hπ : w718279 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (w547425 π Z H)] {U' : P.Opens} (hU' : IsAffineOpen U')
    {m : ℕ} (c : w624375 p U' m) (S : Finset (Fin m)) (j₀ : Fin m) (w095346 : j₀ ∈ S)
    (hZU : w360251 Z U' = c.w230504 S)
    (w107961 : w360251 H U' = c.w230504 {j₀})
    (w721131 : c.v724479 j₀ ∈ (w054139 k p A μ).ideal ⟨U', hU'⟩)
    (x₁ : P₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ U') :
    w719531 k (π ≫ p) A₁ μ (w138317 π Z H) x₁ := by
  classical
  obtain ⟨s, hs, w789495⟩ := w286857 π c S hπ hZU x₁ hx₁
  set B := w966279 π c S hπ hZU s hs with w332491
  obtain ⟨V, _, hxV, w415589, w440107, -⟩ :=
    w575558 (π ≫ p) x₁ B.domain w789495
  have hE : w360251 (w642662 π Z) B.domain = B.w667821.w230504 {s} :=
    B.w040769 Z hs hZU
  have w846563 : w700544 (B.w667821.w230504 {s}) := by
    refine w323596 (p := B.domain.ι ≫ (π ≫ p)) _ (fun x => ?_)
    exact ⟨⊤, trivial, m, B.w667821.w268382 ⊤,
      Or.inr ⟨s, B.w667821.w928003 ⊤ {s}⟩⟩
  have key : w360251 (H.comap π) B.domain ≤
      B.w667821.w230504 {s} * w360251 (w054139 k (π ≫ p) A₁ μ) B.domain := by
    have h1 : w360251 (H.comap π) B.domain
        ≤ w360251 ((w054139 k p A μ).comap π) B.domain := by
      rw [B.w581809 H, B.w581809 (w054139 k p A μ)]
      refine Scheme.IdealSheafData.comap_mono _ ?_
      rw [w107961]
      exact (w258078 k p hU' c j₀
        (w054139 k p A μ)).2 w721131
    have h2 : w360251 ((w054139 k p A μ).comap π) B.domain ≤
        w360251 (w642662 π Z * w054139 k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mono _
        (w497846 k p π Z E w512847 hπ A A₁ μ hμ hA w592256)
    have hmul : w360251 (w642662 π Z * w054139 k (π ≫ p) A₁ μ) B.domain =
        w360251 (w642662 π Z) B.domain *
          w360251 (w054139 k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.w918994 _ _ _
    rw [hmul, hE] at h2
    exact h1.trans h2
  by_cases hj : j₀ = s
  · have w255900 : w360251 H U' = c.w230504 {s} := by rw [w107961, hj]
    have hcomap : w360251 (H.comap π) B.domain = B.w667821.w230504 {s} :=
      B.w931822 H w255900
    have hST : w360251 (w138317 π Z H) B.domain        = ⊤ :=
      B.w411354 Z H hs hZU w255900
    have htop : w360251 (w054139 k (π ≫ p) A₁ μ)       B.domain = ⊤ := by
      refine top_le_iff.1 (w846563.w767688 ?_)
      rw [Scheme.IdealSheafData.mul_top]
      exact le_trans (le_of_eq hcomap.symm) key
    have hdisj : Disjoint (w185976 A₁ μ) ((V : Set ↥P₁)) := by
      rw [Set.disjoint_left]
      intro x hxc hxV
      have hx1 : x ∈ (w054139 k (π ≫ p) A₁ μ).support  :=
        w240407 k (π ≫ p)                              A₁ hμ hxc
      exact w042609 _ B.domain                         htop x (w415589 hxV) hx1
    exact ⟨V, w440107, hxV, Or.inl ⟨hdisj, w723250     _ w415589 hST⟩⟩
  · have hcomap : w360251 (H.comap π) B.domain =
        B.w667821.w230504 {j₀} * B.w667821.w230504 {s} :=
      B.w655632 H j₀ w095346 hj w107961
    have hST : w360251 (w138317 π Z H) B.domain = B.w667821.w230504 {j₀} :=
      B.w188167 Z H hs hZU j₀ w095346 hj w107961
    have w171211 : B.w667821.w230504 {j₀} ≤
        w360251 (w054139 k (π ≫ p) A₁ μ) B.domain := by
      refine w846563.w767688 ?_
      rw [mul_comm (B.w667821.w230504 {s}) (B.w667821.w230504 {j₀})]
      exact le_trans (le_of_eq hcomap.symm) key
    have w340636 : w360251 (w138317 π Z H) V =
        (B.w667821.v243971 w415589).w230504 {j₀} :=
      w575961 w415589 B.w667821 (w138317 π Z H) {j₀} hST
    refine ⟨V, w440107, hxV, Or.inr ⟨m, B.w667821.v243971 w415589, j₀, w340636, ?_⟩⟩
    show (B.w667821.v243971 w415589).w230504 {j₀} ≤
      w360251 (w054139 k (π ≫ p) A₁ μ) V
    have h4 : w360251 (w138317 π Z H) B.domain ≤
        w360251 (w054139 k (π ≫ p) A₁ μ) B.domain := by
      rw [hST]; exact w171211
    have h5 := w347732 w415589 h4
    rw [← w340636]
    exact h5

theorem w576764 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (w512847 : w537593 p Z E) (hπ : w718279 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ w185976 A μ) (hA : A ≤ Z ^ μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hH : w636910 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∈ Z.support) :
    w719531 k (π ≫ p) A₁ μ (w138317 π Z H) x₁ := by
  classical
  have w338755 : π.base x₁ ∈ w185976 A μ := hsupp hx₁
  have w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    w283135 Z E w512847
  have w930502 : w537593 p Z ([] : List P.IdealSheafData) := w295474 p Z
  have w523757 : H ≤ Z := w392148 k p Z E w512847 A μ hμ hsupp H hH
  have w937731 : w059955 p (H :: ([] : List P.IdealSheafData)) :=
    w583957 p A μ H hH
  obtain ⟨U, hU, w453528, m, c, w501155, S, m', c', w271445, w980239, hZU, w107961, w833458, _, w178908, hj0⟩ :=
    w017689 p Z H [] w937731 w930502 w523757 (π.base x₁) hx₁
  have w593279 : ∀ i ∈ S, c.v724479 i ∈ (hU.primeIdealOf ⟨π.base x₁, w453528⟩).asIdeal := by
    intro i hi
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m))) :=
      c.w301477 hU Z S hZU
    have h2 : c.v724479 i ∈ Z.ideal ⟨U, hU⟩ := by
      rw [h1]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact w644406 Z hU w453528 hx₁ h2
  obtain ⟨a, hcoeff, j, w839087, haj, -⟩ :=
    w178512 p hU w453528 c w501155 S c' w271445 w980239 Z H [] hx₁ w833458 hZU w107961 w178908
      hj0 w523757
  obtain ⟨V, hV, hVU, hzV, w246706, w076920, hcj, w575102⟩ :=
    w467594 p hU c w453528 S a j w839087 w593279 haj
  have w259312 : w360251 Z V = w246706.w230504 S := by
    refine w171447 hV w246706 Z S ?_
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m))) :=
      c.w301477 hU Z S hZU
    have h2 := w483822 Z hU hV hVU (c.v724479 '' (S : Set (Fin m))) h1
    rw [h2, Set.image_image]
    rw [← w594283
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (c.v724479 i)) S
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (a i)) j w839087 w575102]
    congr 1
    refine Set.image_congr ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hcj, map_sum]
      exact Finset.sum_congr rfl (fun t _ => (map_mul _ _ _).symm)
    · rw [Function.update_of_ne hij, w076920 i hij]
  have w760078 : w360251 H V = w246706.w230504 {j} := by
    refine w171447 hV w246706 H {j} ?_
    have h1 : H.ideal ⟨U, hU⟩ =
        Ideal.span (c'.v724479 '' ((({w271445} : Finset (Fin m')) : Set (Fin m')))) :=
      c'.w301477 hU H {w271445} w107961
    have h2 := w483822 H hU hV hVU _ h1
    have w313712 : (P.presheaf.map (homOfLE hVU).op).hom (c'.v724479 w271445) = w246706.v724479 j := by
      rw [hcoeff, hcj]
    rw [h2]
    simp only [Finset.coe_singleton, Set.image_singleton, w313712]
  obtain ⟨W, hW, w925840, w869464⟩ := hH (π.base x₁)
  have w575705 : w360251 H W ≤ w360251 (w054139 k p A μ) W := by
    rcases w869464 with ⟨hdisj, -⟩ | ⟨w827369, w333408, w215264, w520568, w878767⟩
    · exact absurd w925840 (Set.disjoint_left.mp hdisj w338755)
    · rw [w520568]
      exact w878767
  obtain ⟨V', _, w068154, w345727, w342551, -⟩ :=
    w575558 p (π.base x₁) (V ⊓ W) ⟨hzV, w925840⟩
  have w527709 : V' ≤ V := fun y hy => (w345727 hy).1
  have w332139 : V' ≤ W := fun y hy => (w345727 hy).2
  have w361710 : w360251 Z V' = (w246706.v243971 w527709).w230504 S :=
    w575961 w527709 w246706 Z S w259312
  have w871554 : w360251 H V' = (w246706.v243971 w527709).w230504 {j} :=
    w575961 w527709 w246706 H {j} w760078
  have w927205 : (w246706.v243971 w527709).v724479 j ∈ (w054139 k p A μ).ideal ⟨V', w342551⟩ := by
    refine (w258078 k p w342551 (w246706.v243971 w527709) j
      (w054139 k p A μ)).1 ?_
    rw [← w871554]
    exact w347732 w332139 w575705
  exact w054767 k p π Z E w512847 hπ A A₁ μ hμ hA w592256 H
    w342551 (w246706.v243971 w527709) S j w839087 w361710 w871554 w927205 x₁ w068154

theorem w721518 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (w512847 : w537593 p Z E) (hπ : w718279 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hH : w636910 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∉ Z.support) :
    w719531 k (π ≫ p) A₁ μ (w138317 π Z H) x₁ := by
  classical
  obtain ⟨U, hU, hxU, w869464⟩ := hH (π.base x₁)
  have hxc : π.base x₁ ∈ Z.support.compl := hx₁
  obtain ⟨V, _, hxV, w525143, w440107, -⟩ :=
    w575558 p (π.base x₁) (U ⊓ Z.support.compl) ⟨hxU, hxc⟩
  have hVU : V ≤ U := fun y hy => (w525143 hy).1
  have w137000 : x₁ ∈ π ⁻¹ᵁ V := hxV
  have w460915 : ∀ K : P.IdealSheafData,
      w360251 (K.comap π) (π ⁻¹ᵁ V) = (w360251 K V).comap (π ∣_ V) := by
    intro K
    rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have w465970 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine w764008 _ (Z.comap π) (fun y => ?_)
    show (y.1 : ↥P₁) ∉ (Z.comap π).support
    have hy : π.base y.1 ∈ V := y.2
    rw [Scheme.IdealSheafData.support_comap]
    exact (w525143 hy).2
  have hST : w360251 (w138317 π Z H) (π ⁻¹ᵁ V) =
      w360251 (H.comap π) (π ⁻¹ᵁ V) :=
    w250721 π Z H V w465970
  rcases w869464 with ⟨hdisj, w876690⟩ | ⟨n, c, j₀, w107961, w171211⟩
  · obtain ⟨V₁, _, w342491, w461231, w019710, -⟩ :=
      w575558 (π ≫ p) x₁ (π ⁻¹ᵁ V) w137000
    refine ⟨V₁, w019710, w342491, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro y hy hyV
      have h1 : π.base y ∈ w185976 A μ :=
        w491926 k p π Z E w512847 hπ A A₁ μ hμ hA w592256 y hy
      have h2 : π.base y ∈ V := w461231 hyV
      exact (Set.disjoint_left.mp hdisj h1) (hVU h2)
    · have h3 : w360251 (H.comap π) (π ⁻¹ᵁ V) = ⊤ :=
        w502470 π V H (w723250 H hVU w876690)
      have h4 : w360251 (w138317 π Z H) (π ⁻¹ᵁ V) = ⊤ := by rw [hST, h3]
      exact w723250 _ w461231 h4
  · have w760078 : w360251 H V = (c.v243971 hVU).w230504 {j₀} :=
      w575961 hVU c H {j₀} w107961
    have w259312 : Z.comap V.ι = ⊤ := by
      refine w764008 V.ι Z (fun y => ?_)
      show (y.1 : ↥P) ∉ Z.support
      exact (w525143 y.2).2
    have w623430 : IsIso (π ∣_ V) := by
      have hb := hπ.v243971 V
      rw [w259312] at hb
      exact hb.w468931
    have w340636 : w360251 (w138317 π Z H) (π ⁻¹ᵁ V) =
        (w012815 π (c.v243971 hVU)).w230504 {j₀} := by
      rw [hST, w460915 H, w760078, w892968]
    have w624702 : (w012815 π (c.v243971 hVU)).w230504 {j₀} ≤
        w360251 (w054139 k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      have h1 : w360251 H V ≤ w360251 (w054139 k p A μ) V := by
        refine w347732 hVU ?_
        rw [w107961]
        exact w171211
      have h2 : (w012815 π (c.v243971 hVU)).w230504 {j₀} ≤
          w360251 ((w054139 k p A μ).comap π) (π ⁻¹ᵁ V) := by
        rw [w892968, w460915 (w054139 k p A μ), ← w760078]
        exact Scheme.IdealSheafData.comap_mono _ h1
      refine h2.trans ?_
      refine Scheme.IdealSheafData.comap_mono _ ?_
      refine le_trans (w497846 k p π Z E w512847 hπ A A₁ μ hμ hA w592256) ?_
      exact w928597 _ _
    obtain ⟨V₁, _, w342491, w461231, w019710, -⟩ :=
      w575558 (π ≫ p) x₁ (π ⁻¹ᵁ V) w137000
    have w322284 : w360251 (w138317 π Z H) V₁ =
        ((w012815 π (c.v243971 hVU)).v243971 w461231).w230504 {j₀} :=
      w575961 w461231 (w012815 π (c.v243971 hVU))
        (w138317 π Z H) {j₀} w340636
    refine ⟨V₁, w019710, w342491,
      Or.inr ⟨n, (w012815 π (c.v243971 hVU)).v243971 w461231, j₀, w322284, ?_⟩⟩
    show ((w012815 π (c.v243971 hVU)).v243971 w461231).w230504 {j₀} ≤
      w360251 (w054139 k (π ≫ p) A₁ μ) V₁
    have h4 : w360251 (w138317 π Z H) (π ⁻¹ᵁ V) ≤
        w360251 (w054139 k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      rw [w340636]
      exact w624702
    have h5 := w347732 w461231 h4
    rw [← w322284]
    exact h5

theorem w427076 (k : Type u) [Field k]
    [CharZero k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (A : P.IdealSheafData)
    (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ w185976 A μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hH : w636910 k p A μ H) :
    w636910 k (π ≫ p) A₁ μ (w138317 π Z H) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w512847 hπ
  have hA : A ≤ Z ^ μ := w545916 p Z A E w512847 μ hsupp
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · exact w576764 k p π Z E w512847 hπ A A₁ μ hμ hsupp hA
      w592256 H hH x₁ hx
  · exact w721518 k p π Z E w512847 hπ A A₁ μ hμ hA
      w592256 H hH x₁ hx

theorem w380308 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [LocallyOfFiniteType (π ≫ p)]
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (w512847 : w537593 p Z E)
    (hπ : w718279 π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (w661588 : ∀ x : P, w900427 A x ≤ (μ : ℕ∞))
    (hsupp : (Z.support : Set ↥P) ⊆ w185976 A μ)
    (w592256 : w642662 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData) :
    w636910 k p A μ H →
      w636910 k (π ≫ p) A₁ μ (w138317 π Z H) := by
  intro hH
  exact w427076 k p π Z E w512847 hπ A A₁ μ hμ
    hsupp w592256 H hH

end Transport

end w947660
