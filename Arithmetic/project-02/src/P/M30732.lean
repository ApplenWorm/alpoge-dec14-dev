import P.M14448
import P.M14031
import P.M98155

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open Scheme (w799124)
open scoped ENNReal NNReal TensorProduct

namespace w147235
variable {E : Type} [Field E] [NumberField E] (C : w285463 E) {d : Derivation E C.field C.field} {t : C.field}

theorem v754893 (k : w032377) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • v440608 E m (D E _ t) :=
  have := (k.w346957 E C.field (k.w395860 E C).1.1).1 t ht
  (k.powers E C.field (k.w395860 E C).1.1 t m ⟨ht, inferInstance⟩).1

theorem w395860 (k : w032377) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) (φ : C.field) :
    (φ • v440608 E m (D E _ t) ∈ C.w112251 ∅ m ↔ w799124 d m φ) ∧ ∀ (v : AbsoluteValue E ℝ) (O : ValuationSubring E),
      (∀ a, a ∈ O ↔ v a ≤ 1) → (w931088 (φ • v440608 E m (D E _ t)) v ↔ v795747 d O m φ) := by
  obtain ⟨d', -, h2, h3, -, h4⟩ := Scheme.w367293 k.tow123865 E C t ht
  obtain rfl : d = d' := Derivation.ext fun a => by
    rw [← Derivation.liftKaehlerDifferential_comp_D, h2 a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D, d1, smul_eq_mul, mul_one]
  refine ⟨h3 m φ, fun v O hO => ⟨fun h W hW => h4 m φ v h W fun a => (hW a).trans (hO a), fun h W hW => ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := h W fun a => (hW a).trans (hO a).symm
  exact ⟨c, hc, u, by rw [h2 u, smul_smul, Scheme.w367293.w193802, smul_smul, div_eq_inv_mul]⟩

theorem w485950 (k : w032377) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) {n : ℕ} (s : Fin n → C.field) :
    Submodule.span E (.range fun j => s j • v440608 E m (D E _ t)) = C.w112251 ∅ m ↔
      ∀ φ, w799124 d m φ ↔ φ ∈ Submodule.span E (.range s) := by
  have hb := v754893 C k ht m
  have h : ∀ φ, φ • v440608 E m (D E _ t) ∈ Submodule.span E (.range fun j => s j • v440608 E m (D E _ t)) ↔
      φ ∈ Submodule.span E (.range s) := fun φ => by
    simp only [Submodule.mem_span_range_iff_exists_fun, ← smul_assoc, ← Finset.sum_smul]
    exact exists_congr fun a => hb.1.eq_iff
  rw [SetLike.ext_iff, hb.2.forall]
  exact forall_congr' fun φ => by rw [h, (w395860 C k ht d1 m φ).1]; exact iff_comm

end w147235
open w147235

theorem w147235 : w659515 := by
  intro k hb E _ _ C d t m h ht d1 _ hm
  refine ⟨fun hV n s γ γ' h1 h2 h3 h4 => hV n t s γ γ' ht h1.1 ((w485950 C k ht d1 m s).2 h1.2)
    (fun v => ⟨(h2 v).1, fun i σ hσ => (k.w144733 ..).trans_le ((h2 v).2 i σ hσ)⟩)
    (fun v => ⟨(h3 v).1, fun i => ((w395860 C k ht d1 m _).2 v.1 _ ((hb E).1 v)).2 ((h3 v).2 i)⟩) h4,
    fun hV n t' s γ γ' ht' h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Scheme.w550050 k.tow123865 E C m t' t hm ht' ht
  have hs : ∀ a : Fin n → E, ∑ j, a j • (s j * c) = (∑ j, a j • s j) * c := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  refine hV n (fun j => s j * c) γ γ' ⟨h0.map' (LinearMap.mulRight E c)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ c0)), (w485950 C k ht d1 m _).1 ?_⟩
    (fun v => ⟨(h2 v).1, fun i σ hσ => ?_⟩) (fun v => ⟨(h3 v).1, fun i => ?_⟩) h4
  · simpa only [← (hc _).1] using h1
  · rw [hs, ← (hc _).2]
    exact (h2 v).2 i σ hσ
  · rw [hs, ← (w395860 C k ht d1 m _).2 v.1 _ ((hb E).1 v), ← (hc _).1]
    exact (h3 v).2 i

end w439130.w893729.w052580
