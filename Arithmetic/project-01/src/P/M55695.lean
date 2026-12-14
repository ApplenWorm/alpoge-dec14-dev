import P.M32477
import P.M72272
import P.M47885
import P.M85387
set_option autoImplicit false

namespace w675311.D
open MvPolynomial w341306 w675311.B Set
namespace w172155
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (v288669 N K)} {G : Fin q → v288669 N K}

theorem w883089 (o : w211197) {g : GL (Fin N) K} (s : w699860 D (move g I) G) (h : GL (Fin N) K) :
    w699860 D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : v288669 N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : v288669 N K →ₐ[K] v288669 N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem w743468 (s : w699860 D I G) (m : GL (Fin q) K) : w699860 D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem w733344 {g : Matrix (Fin N) (Fin N) ℚ} (h : v858801 g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × w276638 N D → K} (h : v892529 (w173945 N D q) y = v892529 (w173945 N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × w276638 N D → K) i, (v892529 (w173945 N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (w782715.w077810 (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((w493630.v325187 _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → v288669 N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : w211197)
include o
theorem v791119 [Fintype ι] (fb : w557887) (w504903 : w477144) (lo : w360574) (w379032 : w627523) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, w767388 ψ O y ↔ w206144 (N - (n + 1)) O (v892529 U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, w565168 y y' → aeval y' u ≠ 0 → ¬ w369230 n D (v892529 U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      w770459 y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (v288669 (n + 1) K), ∀ y' : ι → K, w565168 y y' →
          aeval y' (u * u₀) ≠ 0 → w369230 n D (v892529 U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, w585701 (v609327 (gen (v892529 U y'))) z := by
  by_cases w322294 : w369230 n D (v892529 U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.w585889 N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => w322294 (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, w731638, w969539⟩ := w322294
  obtain ⟨pt, -, -, up⟩ := o.w689634 N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, w526082⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, w837908, w309973, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 w731638 w969539 w526082
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (w504903 E _ s p m y ψ τ π top ind w837908 fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ w206144 (N - (n + 1)) O (v892529 U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := w379032 N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j w731638 w526082).1 (w526082.2.2.trans g2) w309973
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem w059429 {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (w842588 : ∀ y y' : ι → K, v892529 U y = v892529 U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, v892529 U (w754151 a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (v892529 U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : w699860 D (move g I) (v892529 U y)) :
    (∀ γ ∈ w972646 N q, ∃ g, w699860 D (move g I) (v892529 U (w754151 a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, w699860 D (move g I) (v892529 U y')) → ∃ γ, y' = w754151 a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', w020741⟩ => ?_⟩
  · obtain ⟨h, e⟩ := w733344 (K := K) hγ.1
    obtain ⟨m, e'⟩ := w733344 (K := K) hγ.2
    have := w743468 (w883089 o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := w883089 o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (v892529 U y' j)).2 ((w020741 _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, w842588 _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end w172155

attribute [local irreducible] w173945 w276638 in
theorem w876914 : w211197 → w557887 → w477144 → w360574 → w410865 → w975626 → w556502 → w627523 → w287854 := by
  intro o fb w504903 lo of w156992 lb w379032 N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := w156992 N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (v288669 (n + 1) K) (fun y => w369230 n D (v892529 (w173945 N D q) y))
    (fun y χ => w585701 (v609327 (gen (v892529 (w173945 N D q) y))) χ) fun E _ _ y top => w172155.v791119 o fb w504903 lo w379032 hom top ((ha E).2 y).1
  refine ⟨c, fun I w113447 => ?_⟩
  obtain ⟨l1, w079641⟩ := lb K T I w113447
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, w511031, r⟩ := hc {y | ∃ g, w699860 D (move g I) (v892529 (w173945 N D q) y)}
    ⟨fun y h => h.elim fun g sd => w172155.w059429 o (fun _ _ => w172155.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := w079641 O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at w511031
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, w811975.v481252 o.move w511031, r⟩

end w675311.D
