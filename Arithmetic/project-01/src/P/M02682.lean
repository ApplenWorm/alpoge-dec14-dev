module
public import P.M11396

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

private theorem w451074 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    w189907 B y m ≤ Submodule.span B (Set.range (w383236 y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [w189907, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [w383236]⟩)
  | succ m ih =>
    rw [w189907, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [w383236, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : w689945 F B} {π' : w689945 F B'} {𝒟 : w857924 F B T} {w767104 : w857924 F B' T'}
  {φ : 𝒟.w374186 w767104}

private theorem w046591 (hφ : v533563 π π' φ) (a : F.w069212) :
    φ.onFun (w191057 F B T a) = w191057 F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (w475831 B F.w867504 F.origin a : w208618 B F.coord)) =
    (1 : T') ⊗ₜ (w475831 B' F.w867504 F.origin a : w208618 B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem w753177 (hs : π.w141924 𝒟) (hs' : π'.w141924 w767104) (b : B) :
    φ.w830426 (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.w159740 b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem w748451 (t : T) (z : T ⊗[B] w208618 B F.coord) :
    φ.onFun (t • z) = φ.w830426 t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.w333324, ← Algebra.smul_def]

variable (π π' φ) in
private def w789361 (t : T ⊗[B] w189907 B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] w189907 B' F.coord (F.order + 2),
    w811641 F B' T' _ t' = φ.onFun (w811641 F B T _ t) ∧
      ∀ l, w811071 B' T' (π'.form l) t' = φ.w830426 (w811071 B T (π.form l) t)

private theorem w789361.add {t s : T ⊗[B] w189907 B F.coord (F.order + 2)}
    (ht : w789361 π π' φ t) (hs : w789361 π π' φ s) : w789361 π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem w431360 (hφ : v533563 π π' φ) (hs : π.w141924 𝒟)
    (hs' : π'.w141924 w767104) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] w189907 B F.coord (F.order + 2)) : w789361 π π' φ t := by
  have hle : Submodule.span B (Set.range (w383236 F.coord : (Fin (F.order + 2) → _) → K)) ≤
      w189907 B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (w378628 B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, w387345⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, w789361 π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (w451074 F.coord _ w387345) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.w830426 r ⊗ₜ ⟨w383236 F.coord γ, w378628 _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [w811071, π.w581860, π'.w581860, Algebra.smul_def,
          w753177 hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : w189907 B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem w430738 (w926297 : w479461 F B T) (hs : π.w141924 𝒟) (ω : 𝒟.w382262)
    (E : Fin g → F.w400530) (j : Fin g) :
    ∃ t, algebraMap B T (π.w382116.minor π.base) • w811641 F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.v010477 E j i) • (ω : Fin g → T ⊗[B] w208618 B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.v010477 E j i) • (ω : Fin g → T ⊗[B] w208618 B F.coord) i ∈
      𝒟.v124024 (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((w926297.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.w401934.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem w624691 (hF : w278623) (hφ : v533563 π π' φ)
    (hs : π.w141924 𝒟) (hs' : π'.w141924 w767104)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.w382262)
    (E : Fin g → F.w400530) (j : Fin g) {t : T ⊗[B] w189907 B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] w189907 B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.w382116.minor π.base) • w811641 F B T _ t =
      ∑ i, algebraMap B T (π.v010477 E j i) • (ω : Fin g → T ⊗[B] w208618 B F.coord) i)
    (ht' : w811641 F B' T' _ t' = φ.onFun (w811641 F B T _ t)) :
    algebraMap B' T' (π'.w382116.minor π'.base) • w811641 F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.v010477 E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] w208618 B' F.coord) b := by
  have w159613 : ∀ E, φ.onBase (π.w382116.minor E) = π'.w382116.minor E := fun E => by
    rw [π.w414413, hR, π'.w414413]
  have hw : ∀ i, φ.onBase (π.v668546 i) = w678951 (π'.w382116.minor π.base) i := by
    intro i
    simp only [w689945.v668546, w678951]
    split_ifs <;> simp [w159613]
  have w841431 := fun b i => hφ.2.2 b i
  simp only [w689945.v010477, map_mul, w159613, hw] at w841431
  have h := congrArg φ.onFun ht
  simp only [w748451, map_sum, ← ht', w753177 hs hs', w689945.v010477, map_mul, w159613,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.w382116.minor π.base)) := by
    simpa [w159613] using (π.w401934.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [w194980.w556910.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have w379032 := (hF B' K F.w069212 F.w400530 g F.coord π'.w382116 π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, w379032, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [w689945.v010477, map_mul]
  linear_combination (-algebraMap B' T' (π'.w382116.minor (Function.update E j (π'.base b))))
    * w841431 b a

theorem w125771 : w557623 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 w767104 μ μ' φ w926297 hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => w046591 hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := w430738 w926297 hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := w431360 hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (w624691 hF hφ hs hs' hR ω E j ht ht'₁)]

end w439130.w611278.w141474
