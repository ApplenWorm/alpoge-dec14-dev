module
public import P.M92795
public import P.M99656
public import P.M20489

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w683042

def w140899 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def w708965 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ w140899 σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : w140899 σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [w140899, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem w415209 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : w708965 σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem w553900 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (w140899 σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (w140899 σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (w140899 σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← w464983.w641975, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem w575774 {T : w424533 ρ} (hT : ∀ j, T.w449565 j) {t : ℕ} (E : w436414 T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.w300491 R) (x : Fin (r + 1) → R), T.w588642 P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.w300491 R, E.proj Q = P := by
  classical
  obtain ⟨w627596, hx₀⟩ := w553900 ρ b
  obtain ⟨P₀, hP₀⟩ := T.w360555 (hT b) w627596 hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', w082701, w038255⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 w038255
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = w708965 ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (w708965 ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, w987718⟩ := T.w400288 hx
    obtain ⟨Q, hQ'⟩ := hQ _ (w082701 (e.symm i).2)
    have w000881 : IsUnit (w708965 ρ b x hxb w987718 (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, w415209]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ w000881
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        w708965 ρ b x hxb w987718 := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.w787525 (w708965 ρ b x hxb w987718) hP₀
    have hxx : (fun l => w708965 ρ b x hxb w987718 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [w415209, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def v832068 (F : w464983 ρ) (hρ : v178736 ρ) {T : w424533 ρ} (hT : ∀ j, T.w449565 j) {t : ℕ}
    (E : w436414 T t) : w436414 (F.group hρ T hT) t where
  w300491 := E.w300491
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  w208618 := E.w208618
  w365817 := E.w365817
  w722683 h := E.w722683 h
  exact := E.exact
  lift := E.lift

theorem w740271 (F : w464983 ρ) (hρ : v178736 ρ) {T : w424533 ρ} (hT : ∀ j, T.w449565 j)
    {t : ℕ} (E : w436414 T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.w300491 R) (x : Fin (r + 1) → R), T.w588642 P (F.w667821 d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.w300491 R, E.proj Q = P) :
    (v832068 F hρ hT E).w275534 := by
  intro d
  obtain ⟨w775185, hz⟩ := w553900 F.v919740 d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).w360555 trivial w775185 hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact w775185)
  obtain ⟨Q₀, w686030⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (w708965 F.v919740 d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).w588642 (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, w686030]
    have h := (F.group hρ T hT).w787525 (w708965 F.v919740 d z.1 z.2.1 z.2.2) hP₀
    have w808970 : (fun l => w708965 F.v919740 d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [w415209, aeval_X]
    rw [w808970] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (w708965 F.v919740 d z.1 z.2.1 z.2.2) = w708965 F.v919740 d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, w415209, aeval_X, hzy l]
    rw [hcomp]

theorem w909559 {T : w424533 ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.w300491 k)
  obtain ⟨hxj, w987718⟩ := T.w400288 hx
  have h := hga j k x hxj w987718
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end w683042

theorem w436414.v189658 (hρ : v178736 ρ) {T : w424533 ρ} (hT : ∀ j, T.w449565 j) {t : ℕ}
    (X : w436414 T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : w424533 ρ₁) (X₁ : w436414 T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.w300491 R ≃+ X₁.w300491 R), v178736 ρ₁ ∧ (∀ j, T₁.w449565 j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.w300491 R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.w275534 := by
  choose m g a hga hlift using w683042.w575774 hT X
  obtain ⟨F, hF⟩ := w069474 hρ g a hga (w683042.w909559 (T := T) a g hga)
  refine ⟨F.r₁, F.w074898, F.v919740, F.group hρ T hT, w683042.v832068 F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.w638796 hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine w683042.w740271 F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.w400288 hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end w387988.w430892
