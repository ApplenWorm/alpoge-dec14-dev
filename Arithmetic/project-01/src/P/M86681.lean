import P.M86899
import P.M51036

set_option autoImplicit false
namespace w258468.w338631
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem v083616 (w676138 : w803620.w846000) (w641148 : w803620.w710439) (w130539 : w258468.w928547) (w751425 : w258468.w881521) (w031609 : w258468.w435401) (w142557 : w258468.w332352) (w554610 : w258468.w229242) : w258468.w327128 := by
  intro E R kl m C N s r κ e ξ η f ⟨w575353, m0, w085608, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, w654577, w020604, w170434⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, w513421, hχ⟩ := w763651 φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, w201609 n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((w142557 F L φ _ κ).2 σ).2 _ w020604
  have lang : w805659 Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (w130539 E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 w654577 q
    obtain ⟨n, n1, w570428, w074350⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, w074350, by omega, by rw [w570428]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (w053718 χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.w909576 F W := w181515 w676138 w641148 w513421 (fun o => v784864 χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 w085608) ind m0 fun fg D w357546 o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (w554610 F W χ _ κ s r η m (f o) _ w513421 w020604 (w031609 F W fg _ _ D w357546 inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have w322294 : ∀ i j, v749107 N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (v749107 N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [v749107, map_sum, map_mul]
    rfl
  have e1 := fun i => w053718 (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (w322294 i)
  have e2 := w053718 φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := w751425 E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ w170434 (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (v749107 N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, w575353⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, w575353⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, w575353⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, w575353⟩) / f none))
end w258468.w338631
