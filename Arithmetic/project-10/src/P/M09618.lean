module
public import P.M62182
public import P.M69414
public import P.M05935
public import P.M02118
public import P.M14790
public import P.M68593

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma w283021 (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma w413415 (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((w020799 L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem w465274 : w892340 := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, w197245, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => w924160 a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using w197245 1 τ
  have hcont : Continuous (w924160 a) := w845010 hΦ
  choose l hl using hlim
  have w512847 : {τ : ℍ | f τ = 0}.Countable := w178636 f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * w924160 a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => w413415 L _).union
      (w512847.biUnion fun z _ => w413415 L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, w819670⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 w819670
  have hwit : ∀ x ∈ {w | w703991 M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * w924160 a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => w235224 hP hx
  choose! q ρ w966998 w586594 w461186 using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have w926297 : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | w703991 M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | w703991 M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have w904771 : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases w229128 U (ρ := fun x => ρ x i)
        (w926297.mono fun x hx => w966998 x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * w924160 a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (w926297.mono fun x hx => by
          simpa [hx.2 i] using w586594 x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ w242663 using w904771
  have w711984 : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((w283021 _).continuousAt.tendsto.comp (w242663 i)).congr' ?_
    exact w926297.mono fun x hx => by simp [hx.2 i]
  have w423081 : ∀ i, (c : ℂ) * w924160 a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (w711984 i)).const_mul (c : ℂ)).sub hxw)
      (w926297.mono fun x hx => w586594 x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, w423081, ?_⟩)
  intro i j γ hγ w457136
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * w924160 a _ - w ∈ L.lattice} from w423081 j))))).elim
  obtain ⟨V, hV, hinj⟩ := w344156 hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have w268584 : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have w439970 : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := w457136
    have := (w283021 γ).continuousAt.tendsto.comp (w711984 i)
    rw [w439970] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * w924160 a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * w924160 a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := w926297.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := w586594 x hx.1 i
    have h3 := w586594 x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have w606401 : Tendsto (fun x => (c : ℂ) * w924160 a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * w924160 a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp w268584).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (w711984 j)).const_mul (c : ℂ))
    simpa using this
  have h0 := w377543 L hd w606401
  obtain ⟨x, hx, h0x, w021286, w026434⟩ := (w926297.and (h0.and ((w268584.eventually_mem hV).and ((w711984 j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj w021286 w026434 (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact w461186 x hx.1 i j γ hγ heq

end w387988
