import P.M67406
import P.M19154
import P.M03370

set_option autoImplicit false
noncomputable section
namespace w803620.w707098
open Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037 w139207 w023119)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w538126 w364730)
open w740347.w821864.w314287 (w315637 w806458 w910035 w138166 w909459 w499298)
open w848704 (w687479)
theorem w510753 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  { w684624 w687479 K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem v099498 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : w387038 z D) : w196953 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.v709014⟩
theorem v784864 {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem w898319 (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem w106505 (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem w538789 (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem v537254 {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← w898319] at c
  refine c ?_
  have d := (w538789 Ω _ _ e).le a
  rwa [span_span_of_tower, w538789] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem w731930 [w878349 A B] [w878349 B T] [w878349 A T] : IsScalarTower (w452652 A) (w452652 B) (w452652 T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := w806458 _ c
  rw [w315637, w315637, w315637, ← IsScalarTower.algebraMap_apply]
theorem w536965 [w878349 B S] [w878349 B T] {j : R →ₐ[Ω] L} {j' : w452652 S →ₐ[w452652 B] w452652 T} (h : ∀ g, j' (w398963 _ g) = w398963 _ (j g)) (E : Submodule Ω R) :
    (w199037 B S E).map j'.toLinearMap = w199037 B T (E.map j.toLinearMap) := by
  rw [w199037, w199037, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Algebra Ω L] [Algebra w687479 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : w696482 w687479} {ι : I → R →ₐ[Ω] L}
theorem w859727 {p : ℕ} [w878349 (W Ω p) (W R p)] [w878349 (W Ω p) (W L p)] {ι' : I → w452652 (W R p) →ₐ[w452652 (W Ω p)] w452652 (W L p)} (h : ∀ i g, ι' i (w398963 _ g) = w398963 _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (w452652 (W Ω p)) (w452652 (W R p))} (l : F ≤ w199037 _ _ V) :
    span (w452652 (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ v379560 W V p F) ∧ a = w398963 (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [w106505]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => w398963 _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, w364730 _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => w538126.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show w398963 _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, w364730 _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower w687479 Ω R] [IsScalarTower w687479 Ω L] [w682062 w687479 Ω] [w682062 w687479 R] [w682062 w687479 L]
variable (Ω R L) in
theorem w123296 (hW : v035323 W) : ∀ᶠ p in w727035, Nonempty (w878349 (W w687479 p) (W Ω p)) ∧ Nonempty (w878349 (W w687479 p) (W R p)) ∧ Nonempty (w878349 (W w687479 p) (W L p)) ∧
    Nonempty (w878349 (W Ω p) (W R p)) ∧ Nonempty (w878349 (W Ω p) (W L p)) := by
  filter_upwards [(w537204 W hW w687479 Ω).1, (w537204 W hW w687479 R).1, (w537204 W hW w687479 L).1, (w537204 W hW Ω R).1, (w537204 W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : v035323 W) : ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Ω p) (W L p)], ∃ ι' : I → w452652 (W R p) →ₐ[w452652 (W Ω p)] w452652 (W L p),
    (∀ i g, ι' i (w398963 _ g) = w398963 _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in w727035, ∃ β, w139207 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower w687479 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars w687479).commutes c).symm
    exact (w537204 W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.w221899⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := w806458 _ c
    rw [w315637, w315637]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem w115084 (hW : v035323 W) {U : Submodule w687479 L} (f : U.FG) (j : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W w687479 p) (W L p)], w199037 (W w687479 p) (W L p) (U ^ j) = w199037 _ _ U ^ j := by
  filter_upwards [w910035 w537204 hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem w139160 (hW : v035323 W) {U : Submodule w687479 L} (f : U.FG) : ∀ᶠ p in w727035, ∀ [w878349 (W w687479 p) (W Ω p)] [w878349 (W w687479 p) (W L p)] [w878349 (W Ω p) (W L p)],
    span (w452652 (W Ω p)) (w199037 (W w687479 p) (W L p) U : Set (w452652 (W L p))) = w199037 _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(w537204 W hW w687479 L).2.2.1 s s.finite_toSet, (w537204 W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := w731930 (W w687479 p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem w294552 (hW : v035323 W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Ω p) (W L p)] (ι' : I → w452652 (W R p) →ₐ[w452652 (W Ω p)] w452652 (W L p)),
    (∀ i g, ι' i (w398963 _ g) = w398963 _ (ι i g)) → w199037 (W Ω p) (W L p) (pm ι V) = pm ι' (w199037 _ _ V) := by
  filter_upwards [w910035 w537204 hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (w536965 (h i) V).symm)
theorem w133764 [DecidableEq I] (w715666 : w743359) (hW : v035323 W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : w387038 (k := w687479) (Z t y ι) D₂) : ∀ᶠ p in w727035, ∀ [w878349 (W w687479 p) (W Ω p)] [w878349 (W w687479 p) (W R p)] [w878349 (W w687479 p) (W L p)] [w878349 (W Ω p) (W R p)] [w878349 (W Ω p) (W L p)],
    (∃ C, w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', w033648 p (w398963 (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → w452652 (W R p) →ₐ[w452652 (W Ω p)] w452652 (W L p)),
      (∀ i g, ι' i (w398963 _ g) = w398963 _ (ι i g)) → ∀ C C', w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → w033648 p (w398963 (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (w452652 (W Ω p)) (w452652 (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (w452652 (W w687479 p)) (w452652 (W L p)),
          w813283 p (w398963 _ ∘ y) C Θ F → span (w452652 (W Ω p)) (G : Set (w452652 (W L p))) = pm ι' Θ → span (w452652 (W Ω p)) (C' '' (span (w452652 (W w687479 p))
            (insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W L p)) ∘ w398963 _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(w595857 W hW Ω Ω).2 _ _ D₀ (v099498 f₀), (w595857 W hW R R).2 _ _ D₁ (v099498 f₁), (w595857 W hW L L).2 _ _ D₂ (v099498 f₂), (w537204 W hW w687479 L).1, w138166] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨w023119 p (w452652 (W w687479 p)) _ _ _ E₁ pp g₁, w023119 p (w452652 (W w687479 p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 _ ∘ t) (w398963 _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(w315637 _ _).symm, rfl]
  have e2 : w398963 (W L p) ∘ Z t y ι = Z (w398963 _ ∘ t) (w398963 _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(w315637 _ _).symm, (h _ _).symm]
  have := w731930 (W w687479 p) (W Ω p) (W R p)
  have := w731930 (W w687479 p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact w715666 p (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) τ κ (w398963 _ ∘ t) (w398963 _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (w452652 (W L p)) I ι' C' hC'
end
end w803620.w707098
