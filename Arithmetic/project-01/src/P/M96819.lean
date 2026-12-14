import P.M50898
import P.M36364

set_option autoImplicit false

open MvPolynomial

namespace w341306
namespace w376627
variable {n d : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem v182749 (f : A →+* B) (x : w276638 n d → A) : map f (w596710 x) = w596710 (f ∘ x) := by
  simp only [w596710, map_sum, map_monomial, Function.comp]

theorem hom (x : w276638 n d → A) : (w596710 x).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun α _ =>
  isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.1 α.2).1)

theorem co {L : Type} [Field L] (O : ValuationSubring L) (x : w276638 n d → L) : (∀ α, (w596710 x).coeff α ∈ O) ↔ ∀ i, x i ∈ O := by
  simp only [w596710, coeff_sum, coeff_monomial]
  refine ⟨fun h i => ?_, fun h α => sum_mem fun i _ => ?_⟩
  · simpa [Subtype.coe_inj] using h i
  · split_ifs
    exacts [h i, zero_mem O]

theorem v034202 (el : w629461) (w582664 : w711768) (gi : w996879) (n d : ℕ) : ∃ (s : ℕ) (ψ : Fin s → MvPolynomial (w276638 n d) ℚ),
    ∀ (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (y : w276638 n d → L), d ≠ 0 → (d : L)⁻¹ ∈ O →
      (w966096 O (w596710 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := el n d
  refine ⟨e.s, fun l => val (w596710 (X : w276638 n d → MvPolynomial (w276638 n d) ℚ)) (e.φ l), fun L _ _ O y d0 h => ?_⟩
  have q := ((w582664 n _ (w596710 (X : w276638 n d → MvPolynomial (w276638 n d) ℚ))).2.2.2.2.2.1 L (aeval y : MvPolynomial (w276638 n d) ℚ →ₐ[ℚ] L).toRingHom).2.2.2.1
  rw [v182749, show (aeval y : MvPolynomial (w276638 n d) ℚ →ₐ[ℚ] L).toRingHom ∘ X = y from _root_.funext (aeval_X y)] at q
  rw [gi n d e L O _ (hom y) ((v482476 O (natCast_mem O d)).2 ⟨Nat.cast_ne_zero.2 d0, h⟩), co]
  exact and_congr_right' (exists_congr fun l => by rw [q]; rfl)

end w376627
open w376627

theorem w998169 : w629461 → w711768 → w996879 → w101886 → w838732 → w401930 → w661825 := by
  classical
  intro el w582664 gi fb w511031 w379032 n d K _ _ x d3 top
  obtain ⟨s, ψ, g⟩ := v034202 el w582664 gi n d
  have d0 : d ≠ 0 := by omega
  by_cases c : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, (map_one _).trans_ne one_ne_zero, fun F Ω _ _ _ _ _ T _ => ⟨∅, fun y h z _ => ?_⟩⟩
    obtain ⟨-, l, e⟩ := (g F ⊤ y d0 trivial).1 (h ⊤ fun _ _ => trivial)
    exact (((v482476 ⊤ trivial).1 e).1 (z _ (by_contra fun u => c ⟨l, u⟩))).elim
  obtain ⟨F₀, e₀, s₀⟩ := (g K ⊤ x d0 trivial).2 ⟨fun _ => trivial, c.imp fun l u => (v482476 ⊤ trivial).2 ⟨u, trivial⟩⟩
  replace s₀ := ((w582664 n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 s₀
  rw [e₀] at s₀
  obtain ⟨𝒯, fin, hT⟩ : ∃ 𝒯 : Set (Set K), 𝒯.Finite ∧ ∀ O : ValuationSubring K, Over ℚ O →
      ((∃ T ∈ 𝒯, T ⊆ O) ↔ (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := by
    refine ⟨_, Set.finite_range fun l : {l // aeval x (ψ l) ≠ 0} => insert (aeval x (ψ l))⁻¹ (Set.range x), fun O o => ?_⟩
    have m : (∀ i, x i ∈ O) → ∀ l, aeval x (ψ l) ∈ O := fun h l => eval₂_mem (fun _ _ => o _) h
    refine ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨⟨l, ((v482476 O (m h l)).1 e).1⟩, rfl⟩, Set.insert_subset ((v482476 O (m h l)).1 e).2 (Set.range_subset_iff.2 h)⟩⟩
    rintro ⟨_, ⟨l, rfl⟩, h⟩
    have h' : ∀ i, x i ∈ O := fun i => h (.inr ⟨i, rfl⟩)
    exact ⟨h', l, (v482476 O (m h' l)).2 ⟨l.2, h (.inl rfl)⟩⟩
  obtain ⟨p, m, τ, f, γ, ind, w085608, al, fr⟩ := fb n d ℚ K _ 𝒯 d3 (hom x) s₀ fin fun T t O o u =>
    ⟨_, 1, (g K O x d0 (by simpa using o (d : ℚ)⁻¹)).2 ((hT O o).1 ⟨T, t, u⟩), ((w582664 n _ _).1).symm⟩
  choose Q hQ using fun α => w029846 ind (al α)
  obtain ⟨u₀, w, u0, hw, hF⟩ := w511031 K _ s p m x ψ τ f top c ind w085608 fun O o => by simpa only [hT O o] using fr O o
  obtain ⟨u, u1, hu⟩ := w379032 n d p K x τ γ Q u₀ w top hw hQ
  refine ⟨u * u₀, (map_mul _ _ _).trans_ne (mul_ne_zero u1 u0), fun F Ω _ _ _ _ _ T fg => ?_⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  choose S hS using hu Ω
  refine ⟨(hF F (insert (d : F)⁻¹ T) fg).toFinset.biUnion fun v => S (algebraMap F Ω ∘ v), fun y h z n0 => ?_⟩
  have ae : ∀ P : MvPolynomial (w276638 n d) ℚ, aeval (algebraMap F Ω ∘ y) P = algebraMap F Ω (aeval y P) := fun P =>
    (comp_aeval_apply y (algebraMap F Ω).toRatAlgHom P).symm
  obtain ⟨h', m'⟩ := hS (algebraMap F Ω ∘ fun a => aeval y (w a) / aeval y u₀) (algebraMap F Ω ∘ y) (fun P e => by rw [ae, z P e, map_zero])
    (by rw [ae]; exact (map_ne_zero _).2 n0) fun a => by rw [ae, ae, ← map_div₀]; rfl
  rw [v182749]
  exact ⟨h', Finset.mem_biUnion.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨y, z, right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n0), fun O o =>
    (g F O y d0 (o _ (Finset.mem_insert_self _ _))).1 (h O fun c t => o c (Finset.mem_insert_of_mem t)), fun _ => rfl⟩, m'⟩⟩

end w341306
