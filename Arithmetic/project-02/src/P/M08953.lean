import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w162845

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem v867253 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem v708928 (C : w569116 R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem v776495 (C : w569116 R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem w563119 (C : w569116 R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem w121456 {C : w569116 R g} (hC : C.v225906) (ρ : R →+* R') : (C.map ρ).v225906 where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [v867253, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  w730648 j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.w730648 j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact w563119 C ρ (hC.mul i j)

theorem w528653 [Subsingleton R] (C : w569116 R g) : C.v645707 ∧ IsUnit C.v511422 :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem w094323 (cells : v174840) (hg : 0 < g) (ρ : R →+* R') (C : w569116 R g) {ι : Type}
    (C' : ι → w569116 R g) (hs : IsUnit (small g : R)) (hC : C.v225906) (w721173 : C.w220208 C') :
    (C.map ρ).w220208 fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := w721173.1 a
    have hSt := (cells.w628867 R g C hg hs hC).1 _ b (C' a) hb.1
    have w602311 : (C.map ρ).w864198 (C' a).w658876 (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, w602311, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.w775948 R g C (C' a).w658876 hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [v776495]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).w869807 (C' a).w658876 (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.w628867 R' g (C.map ρ) hg hs' (w121456 hC ρ)).1 _ _ _
        hC''.1).2.1 _ w602311
      show ((C' a).map ρ).v645707 ∧ IsUnit ((C' a).map ρ).v511422
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact w528653 _
  · rw [v708928] at hD
    obtain ⟨a, rfl⟩ := w721173.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem w854062 (cells : v174840) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : w569116 K g)
    (hC : C.v225906) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → w569116 K g), (C.map τ).w220208 C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.w882456 K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := w094323 cells hg (τ.comp i) _ C'' hs' (w121456 hC _) hC''
  rw [v708928] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end w162845

theorem w162845 : w273424 := by
  intro cells w531746 g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC w721173 => w162845.w094323 cells hg ρ C C' hs hC w721173,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := w162845.w854062 cells hg C hC
    (fun τ => ∃ N > 0, G.w073616 N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := w531746 G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end w439130.w705092.w541206.w676963
