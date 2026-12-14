module
public import P.M89142
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w424533
variable (T : w424533 ρ)

private theorem w666783 {R : Type} [CommRing R] [Algebra k R] {P : T.w300491 R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.w588642 P j x) (hy : T.w588642 P j y) : x = y := by
  have h := T.w928753 hx hy
  rwa [(T.w400288 hx).1, one_smul] at h

private theorem w271863 {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.w300491 R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.w588642 (T.map f P) j x) : T.w588642 (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.w787525 g h

private def w750366 {R : Type} [CommRing R] [Algebra k R] (P : T.w300491 R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.w588642 (T.map f P) b x ∧ IsUnit (aeval x q)

end w424533

private theorem w410728 {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem w168889 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (w513829 : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      w410728 (k := k) m]
    exact not_not.2 (w513829 a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem w525397 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem w907617 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem w424533.w350923 (T : w424533 ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.w300491 R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.w588642 (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨w245446, w142204⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.w750366 P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra w713276
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ w713276
    have w056174 : w245446.map f = ⊤ := (w142204 S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, w045795⟩ : ∃ a₀ ∈ w245446, f a₀ ∉ m := by
      by_contra! H
      have w963584 : w245446.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [w056174, top_le_iff] at w963584
      exact hm.ne_top w963584
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (w142204 _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.w588642 (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.w271863 _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact w907617 hd hz h
    have w926297 : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.w750366 P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := w525397 a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := w525397 a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((w410728 (k := k) m _).2 w045795)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have w964064 := T.w666783 hat (T.w271863 f _ hx)
    have hr₀ := hiff.1 (by rw [w964064, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span w926297))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim w045795 ((w410728 (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.w750366 P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.w750366 P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.w750366 P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((w410728 (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.w588642 (T.map f P) b x := by
      refine (w142204 S f).2 (by_contra fun w713276 => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ w713276
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact w168889 m f w245446 (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((w142204 _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun w247376 => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits w247376
    haveI := hm
    obtain ⟨y, hy, w415551⟩ := loc m
    rw [T.w666783 hy (T.w271863 f _ hx), ← comp_aeval_apply] at w415551
    exact (w410728 (k := k) m _).1 w415551 hqm

end w387988.w430892
