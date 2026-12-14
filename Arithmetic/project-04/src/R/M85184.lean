import Mathlib
import R.M92452
import R.M25534
import R.M43690
import R.M86160
import R.M88175
import R.M97060
import R.M70167
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M29073
import R.M32899
import R.M25282
import R.M17658
import R.M18840
import R.M80962

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w986134 {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, w214820⟩ := h1
      rw [← map_mul] at w214820
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp w214820
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have w560534 : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [w560534]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u w450696 huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => w450696 g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have w382856 : z ∈ G := Finset.mem_coe.mp hz
      have w338755 : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u w382856]
      have w795422 : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [w795422]
      exact Ideal.mul_mem_left B _ (huB z w338755)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

private theorem w703320 {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (w : R) (hw : IsUnit (φ w)) (A B : Ideal R)
    (hAB : ∀ a ∈ A, w * a ∈ B) :
    Ideal.map φ A ≤ Ideal.map φ B := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨t, ht⟩ := hw.exists_right_inv
  have h1 : φ (w * a) ∈ Ideal.map φ B := Ideal.mem_map_of_mem φ (hAB a ha)
  have h4 : t * φ (w * a) ∈ Ideal.map φ B := Ideal.mul_mem_left _ _ h1
  rw [map_mul, ← mul_assoc, mul_comm t (φ w), ht, one_mul] at h4
  exact Ideal.mem_comap.mpr h4

theorem w621212 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : w787969 I x = w787969 J x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y : X, y ∈ W → w787969 I y = w787969 J y := by
  obtain ⟨U, hxU, hU⟩ := Scheme.w907608 x
  have w581553 : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let w595158 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have halg : (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) = (X.presheaf.germ U x hxU).hom := rfl
  have hloc : IsLocalization (w581553.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := w581553.isLocalization_stalk ⟨x, hxU⟩
  have w909957 : Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (I.ideal ⟨U, hU⟩)
      = Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (J.ideal ⟨U, hU⟩) := by
    have h1 := w259104 I x ⟨U, hU⟩ hxU
    have h2 := w259104 J x ⟨U, hU⟩ hxU
    rw [h1, h2] at h
    rw [halg]
    exact h
  obtain ⟨u₁, w522366, hu₁⟩ := w986134 _ hloc (I.ideal ⟨U, hU⟩)
    (J.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq w909957)
  obtain ⟨w188269, w489532, hu₂⟩ := w986134 _ hloc (J.ideal ⟨U, hU⟩)
    (I.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq w909957.symm)
  have hmb : ∀ (z : ↥X) (hz : z ∈ U),
      z ∈ X.basicOpen (u₁ * w188269) ↔ IsUnit ((X.presheaf.germ U z hz).hom (u₁ * w188269)) := by
    intro z hz
    exact X.mem_basicOpen (u₁ * w188269) z hz
  have w652994 : IsUnit ((X.presheaf.germ U x hxU).hom (u₁ * w188269)) := by
    have hmem : u₁ * w188269 ∈ (w581553.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
      Submonoid.mul_mem _ w522366 w489532
    have w313712 := IsLocalization.map_units
      (M := (w581553.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (S := ↑(X.presheaf.stalk x)) ⟨u₁ * w188269, hmem⟩
    rw [halg] at w313712
    exact w313712
  refine ⟨X.basicOpen (u₁ * w188269), (hmb x hxU).mpr w652994, ?_⟩
  intro y hy
  have hyU : y ∈ U := X.basicOpen_le (u₁ * w188269) hy
  have w970805 : IsUnit ((X.presheaf.germ U y hyU).hom (u₁ * w188269)) := (hmb y hyU).mp hy
  have hv1 : ∀ a ∈ I.ideal ⟨U, hU⟩, u₁ * w188269 * a ∈ J.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * w188269 * a = w188269 * (u₁ * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₁ a ha)
  have w291978 : ∀ a ∈ J.ideal ⟨U, hU⟩, u₁ * w188269 * a ∈ I.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * w188269 * a = u₁ * (w188269 * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₂ a ha)
  rw [w259104 I y ⟨U, hU⟩ hyU, w259104 J y ⟨U, hU⟩ hyU]
  exact le_antisymm
    (w703320 (X.presheaf.germ U y hyU).hom (u₁ * w188269) w970805 _ _ hv1)
    (w703320 (X.presheaf.germ U y hyU).hom (u₁ * w188269) w970805 _ _ w291978)

private theorem w498876 {R : Type*} [CommRing R] {m : Ideal R} [m.IsPrime]
    {x : R} (hx : x ∈ m.primeCompl) : x ∉ m := hx

private theorem w690582 {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (m : Ideal R) [hmp : m.IsPrime] [IsLocalization m.primeCompl S]
    {A B : Ideal R} (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B)
    {a : R} (ha : a ∈ A) : ∃ t : R, t ∉ m ∧ t * a ∈ B := by
  have hmem : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
    hAB (Ideal.mem_map_of_mem _ ha)
  obtain ⟨⟨b, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp hmem
  have w477650 : algebraMap R S (a * (s : R)) = algebraMap R S (b : R) := by
    rw [map_mul]
    exact hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl S).mp w477650
  have w009678 : (c : R) ∉ m := w498876 c.2
  have w344415 : (s : R) ∉ m := w498876 s.2
  refine ⟨(c : R) * (s : R), ?_, ?_⟩
  · intro hcs
    rcases hmp.mem_or_mem hcs with h1 | h1
    · exact w009678 h1
    · exact w344415 h1
  · have w214820 : ((c : R) * (s : R)) * a = (c : R) * (b : R) := by
      rw [← hc]
      ring
    rw [w214820]
    exact Ideal.mul_mem_left _ _ b.2

private theorem w219789 {R : Type*} [CommRing R] {A B : Ideal R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ a ∈ A, ∃ t : R, t ∉ m ∧ t * a ∈ B) : A ≤ B := by
  intro a ha
  by_contra hab
  obtain ⟨C, w485066⟩ : ∃ C : Ideal R, ∀ r : R, r ∈ C ↔ r * a ∈ B := by
    refine ⟨{ carrier := {r : R | r * a ∈ B}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, fun r => Iff.rfl⟩
    · intro x y hx hy
      show (x + y) * a ∈ B
      rw [add_mul]
      exact B.add_mem hx hy
    · show (0 : R) * a ∈ B
      rw [zero_mul]
      exact B.zero_mem
    · intro c x hx
      show (c • x) * a ∈ B
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ hx
  have w166251 : C ≠ ⊤ := by
    intro w280708
    have h1 : (1 : R) ∈ C := by
      rw [w280708]
      exact Submodule.mem_top
    have h2 := (w485066 1).mp h1
    rw [one_mul] at h2
    exact hab h2
  obtain ⟨m, hm, w906346⟩ := Ideal.exists_le_maximal C w166251
  obtain ⟨t, htm, w371273⟩ := h m hm a ha
  exact htm (w906346 ((w485066 t).mpr w371273))

private theorem w923320 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → w787969 A x ≤ w787969 B x) :
    A.ideal W ≤ B.ideal W := by
  refine w219789 ?_
  intro m hm a ha
  have hmp : m.IsPrime := hm.isPrime
  set y : PrimeSpectrum Γ(Y, W.1) := ⟨m, hmp⟩ with w198322
  set x : ↥Y := W.2.fromSpec.base y with w099048
  have hy : x ∈ W.1 := by
    have hmem : x ∈ Set.range (W.2.fromSpec.base) := ⟨y, rfl⟩
    rw [W.2.range_fromSpec] at hmem
    exact hmem
  let w711235 : Algebra Γ(Y, W.1) ↑(Y.presheaf.stalk x) :=
    (Y.presheaf.germ W.1 x hy).hom.toAlgebra
  have hloc : IsLocalization m.primeCompl ↑(Y.presheaf.stalk x) :=
    W.2.isLocalization_stalk' y hy
  refine w690582 (↑(Y.presheaf.stalk x)) m ?_ ha
  have halg : (algebraMap Γ(Y, W.1) ↑(Y.presheaf.stalk x))
      = (Y.presheaf.germ W.1 x hy).hom := rfl
  rw [halg, ← w259104 A x W hy, ← w259104 B x W hy]
  exact h x hy

private theorem w525228 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → w787969 A x = w787969 B x) :
    A.ideal W = B.ideal W :=
  le_antisymm (w923320 A B W fun x hx => le_of_eq (h x hx))
    (w923320 B A W fun x hx => le_of_eq (h x hx).symm)

theorem w501782 {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (h : ∀ y : X, y ∈ U → w787969 I y = w787969 J y) :
    w360251 I U = w360251 J U := by
  have key : ∀ V : U.toScheme.affineOpens,
      (w360251 I U).ideal V = (w360251 J U).ideal V := by
    intro V
    have w799750 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
    have hWU : (U.ι ''ᵁ V.1) ≤ U := by
      intro z hz
      have hz' : z ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := hz
      obtain ⟨v, -, rfl⟩ := hz'
      exact v.2
    have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := by
      intro v w573381
      have h2 : U.ι.base v ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := ⟨v, w573381, rfl⟩
      exact h2
    have hIJ : I.ideal ⟨U.ι ''ᵁ V.1, w799750⟩ = J.ideal ⟨U.ι ''ᵁ V.1, w799750⟩ := by
      refine w525228 I J ⟨U.ι ''ᵁ V.1, w799750⟩ ?_
      intro z hz
      exact h z (hWU hz)
    show (I.comap U.ι).ideal V = (J.comap U.ι).ideal V
    rw [Scheme.IdealSheafData.w513275 I U.ι ⟨U.ι ''ᵁ V.1, w799750⟩ V e,
      Scheme.IdealSheafData.w513275 J U.ι ⟨U.ι ''ᵁ V.1, w799750⟩ V e, hIJ]
  have h1 : ∀ V : U.toScheme.affineOpens,
      (w360251 I U).ideal V ≤ (w360251 J U).ideal V := fun V => le_of_eq (key V)
  have h2 : ∀ V : U.toScheme.affineOpens,
      (w360251 J U).ideal V ≤ (w360251 I U).ideal V := fun V => le_of_eq (key V).symm
  exact le_antisymm h1 h2

theorem w658043 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : w787969 I x = w787969 J x) :
    ∃ W : X.Opens, x ∈ W ∧ (∀ y : X, y ∈ W → w787969 I y = w787969 J y) ∧
      w360251 I W = w360251 J W := by
  obtain ⟨W, hxW, hW⟩ := w621212 I J x h
  exact ⟨W, hxW, hW, w501782 I J W hW⟩

end w947660
