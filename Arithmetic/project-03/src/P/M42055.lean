module

public import P.M29338

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : w192698 k}
  (𝒜 : v420879 𝒮)

private theorem w574201 (hu : w633308) (w573381 : v719383)
    {a : 𝒜.Index} {w563048 : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).w899665 p w563048)
    (hP : 𝒜.gen.w899665 p P) (l : 𝒮.v493898) (f : 𝒮.Frame) :
    map (𝒜.res a).w830426 (w563048 l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).w830426.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.w335355.injective p
  obtain ⟨w134190, w287526, ϖ, w865852, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.w335355.base.comp (𝒜.res a).onBase =
      (𝒜.res a).w830426.comp (𝒜.loc a).w335355.base :=
    RingHom.ext (𝒜.res a).tow374186.w159740
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).w830426 (w563048 l f)) 1 hP (𝒜.w920673 f)
    fun δ w778160 hδ w010919 => ?_, C_1, one_mul]
  have := w573381 p 𝒮.dim 𝒮.order 𝒮.w987364 𝒮.rank 𝒮.w289150 (𝒜.loc a).w270233 (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.w270233 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.w042895
    𝒮.Coord (𝒜.loc a).w335355 𝒜.gen.w335355 (𝒜.res a).tow556910 (𝒜.loc a).w823243 𝒜.gen.w823243 1 1
    _ _ ((𝒜.loc a).w802952 f) w134190 (w287526 f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) w778160 l.1 l.2
    𝒜.gen.w903289 (𝒜.res a).compatible w865852 (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (w010919.v663963 (𝒜.res a).tow374186)
  simp only [(𝒜.res a).w177226, (𝒜.res a).w524762, (𝒜.loc a).w698718,
    (𝒜.res a).w640002, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem w160417 : w631774 := by
  intro he hu w573381 p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ w563048, (𝒜.loc a).w899665 p w563048 := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).w830426.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose w563048 ha using hloc
  have w428092 a := w574201 𝒜 hu w573381 (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.w638511 z fun a => by
      rw [← w428092 a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).w830426.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).w640002
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = w563048 a l f :=
    map_injective _ (𝒜.res a).w968637 (by rw [map_map, hcomp, hQ, w428092])
  simpa only [hQa] using ha a

end w439130.w611278.v160468
