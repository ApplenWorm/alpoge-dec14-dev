import P.M18148
import P.M78241
import P.M38388

set_option autoImplicit false
namespace w675311.w281487
open MvPolynomial IsLocalRing
variable {N n d a b : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem v791575 {J : Ideal (v288669 N O)} {e : ℕ} {γ : w915440 N n a O} (hγ : w487496 n a b e J γ) {L' : Type} [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L') (hO : O'.comap φ = O) (hx : w662836 J (φ.comp O.subtype) x) (w726451 : ∀ i, x i ∈ O')
    (i : Fin N) (hi : O'.valuation (x i) = 1) : ∃ S, O'.valuation (eval₂ (φ.comp O.subtype) x (γ i S)) = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* O', O'.subtype.comp ψ = φ.comp O.subtype :=
    ⟨(φ.comp O.subtype).codRestrict O' fun y => ValuationSubring.mem_comap.1 (hO.ge y.2), rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : Fin N → O', O'.subtype ∘ x' = x := ⟨fun i => ⟨x i, w726451 i⟩, rfl⟩
  have e1 : ∀ f : v288669 N O, ((eval₂ ψ x' f : O') : L') = eval₂ (φ.comp O.subtype) (O'.subtype ∘ x') f := fun f => by
    rw [← hψ]
    exact eval₂_comp_left O'.subtype ψ x' f
  have e2 : ∀ f, residue O' (eval₂ ψ x' f) = eval₂ ((residue O').comp ψ) (residue O' ∘ x') f := eval₂_comp_left _ _ _
  have w596062 : (residue O' ∘ x') i ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ((O'.valuation_eq_one_iff (x' i)).2 hi)
  obtain ⟨w, c, li, -, c0, w573381⟩ := hγ.2 _ ((residue O').comp ψ) (residue O' ∘ x') (fun z => w596062 (congrFun z i)) fun f hf => by
    rw [← e2, show eval₂ ψ x' f = 0 from Subtype.ext ((e1 f).trans (hx.2 f hf)), map_zero]
  obtain ⟨S, hS⟩ := w675311.w424436.w399324 li
  refine ⟨fun _ => S, ?_⟩
  rw [← e1]
  refine (O'.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 ?_)
  rw [e2, w573381]
  exact mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ w596062)) (Finset.prod_ne_zero_iff.2 fun _ _ => hS)

theorem ext {L' : Type} [Field L'] (O' : ValuationSubring L') (ρ : O →+* O') (w575353 : ∀ u, ρ u = 0 → u = 0)
    (w484899 : ∀ u, IsUnit (ρ u) → IsUnit u) : ∃ φ : L →+* L', (∀ u : O, φ u = ρ u) ∧ O'.comap φ = O := by
  have inj : Function.Injective (O'.subtype.comp ρ) := (injective_iff_map_eq_zero _).2 fun u z => w575353 u (Subtype.ext z)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* L', ∀ u : O, φ u = ρ u := ⟨IsFractionRing.lift inj, fun u => IsFractionRing.lift_algebraMap inj u⟩
  refine ⟨φ, hφ, ValuationSubring.ext _ _ fun y => ?_⟩
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hi := (O.mem_or_inv_mem y).resolve_left hn
    have w253539 : y ≠ 0 := fun z => hn (by rw [z]; exact O.zero_mem)
    have e : (ρ ⟨y⁻¹, hi⟩ : L') * φ y = 1 := by
      rw [← hφ, ← map_mul]
      exact (congrArg φ (inv_mul_cancel₀ w253539)).trans (map_one φ)
    obtain ⟨v, w573381⟩ := (w484899 ⟨y⁻¹, hi⟩ (IsUnit.of_mul_eq_one ⟨φ y, hy⟩ (Subtype.ext e))).exists_right_inv
    have e' : y⁻¹ * (v : L) = 1 := congrArg Subtype.val w573381
    rw [inv_mul_eq_one₀ w253539] at e'
    exact hn (by rw [e']; exact v.2)
  · rw [show φ y = _ from hφ ⟨y, hy⟩]
    exact Subtype.prop _

theorem v187697 {J : Ideal (v288669 N O)} (h : w474107 J) (l : Fin N → O) (hl : ∃ i, IsUnit (l i)) : ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ w662836 J (φ.comp O.subtype) x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (∑ i, φ (l i) * x i) = 1 := by
  obtain ⟨Q, P, hQ, hP, w755196, w989620, w828684, w717005, w794754, -⟩ := h l hl
  obtain ⟨L', _, O', π, w837908, w756299⟩ : ∃ (L' : Type) (_ : Field L') (O' : ValuationSubring L') (π : v288669 N O →+* O'),
      (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := ⟨_, inferInstance, w682172.v485645 w989620⟩
  obtain ⟨φ, hφ, hO⟩ := ext O O' (π.comp C) (fun u z => w828684 u ((w837908 _).1 z)) fun u z => by
    by_contra hn
    exact (w756299 _).1 z (w717005 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)))
  have ev : ∀ f : v288669 N O, eval₂ (φ.comp O.subtype) (fun i => (π (X i) : L')) f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u => rw [eval₂_C]; exact hφ u
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]; rfl
    | mul_X p i hp => rw [eval₂_mul, eval₂_X, hp, map_mul]; rfl
  have w942729 : ∑ i, φ (l i) * (π (X i) : L') = π (∑ i, C (l i) * X i) := by
    rw [← ev, eval₂_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  have u1 : O'.valuation (∑ i, φ (l i) * (π (X i) : L')) = 1 := by
    rw [w942729]
    exact (O'.valuation_eq_one_iff _).1 ((w756299 _).2 w794754)
  refine ⟨L', inferInstance, φ, O', fun i => π (X i), hO, ⟨fun z => ?_, fun f hf => ?_⟩, fun i => (π (X i)).2, u1⟩
  · have : ∀ i, (π (X i) : L') = 0 := congrFun z
    simp only [this, mul_zero, Finset.sum_const_zero, map_zero] at u1
    exact zero_ne_one u1
  · rw [ev, (w837908 f).2 (w755196 hf)]
    rfl

theorem w305471 (o : v119115) (I : Ideal (v288669 N L)) (h : w887255 n d a b (I.comap (map O.subtype))) : w623087 n a b O 1 I := by
  have fl : Flat (I.comap (map O.subtype)) := fun u f u0 m => by
    rw [Ideal.mem_comap, map_mul, map_C] at m
    exact (Ideal.unit_mul_mem_iff_mem I ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 m
  obtain ⟨J, w513829, w097175, rfl⟩ : ∃ J : Ideal (v288669 N O), w887255 n d a b J ∧ w474107 J ∧ J.map (map O.subtype) = I :=
    ⟨_, h, o.w700928 N n d a b O _ h fl, (o.closure N L L O O (RingHom.id O) I fun _ => rfl).1⟩
  obtain ⟨-, on, can, -⟩ := (o.sat N O J).2.2.2.2.2.2 L O.subtype
  obtain ⟨e, γ, hγ⟩ := w513829.canonical
  refine ⟨⟨e, _, can n a b e γ hγ, fun l S α => ?_, fun L' _ φ O' x hO hx w726451 ⟨i, hi⟩ => ?_⟩, fun l w547643 ⟨i, hi⟩ => ?_⟩
  · rw [coeff_map]
    exact Subtype.prop _
  · obtain ⟨S, hS⟩ := v791575 O hγ φ O' x hO ((on L' φ x).1.1 hx) w726451 i hi
    refine ⟨i, S, ?_⟩
    rw [map_one, map_one, eval₂_map, hS]
  · obtain ⟨L', _, φ, O', x, h1, h2, h3, h4⟩ := v187697 O w097175 (fun i => ⟨l i, w547643 i⟩) ⟨i, (O.valuation_eq_one_iff _).2 hi⟩
    refine ⟨L', inferInstance, φ, O', x, h1, (on L' φ x).1.2 h2, h3, ?_⟩
    rw [map_one, map_one]
    exact h4.ge
end w675311.w281487

namespace w675311
theorem w105470 : v119115 → w652263 := fun o _ _ _ _ _ _ _ _ O _ h => w281487.w305471 O o _ h.2
end w675311
