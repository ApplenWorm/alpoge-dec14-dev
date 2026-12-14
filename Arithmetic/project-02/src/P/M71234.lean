import P.M70313
import P.M03498
import P.M54676

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w923725 : w045873 := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, w390442 hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, w085608, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have w427552 : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun w085608 ⟨z, hz⟩
  have w708880 : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v w573381 => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 w573381
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [w427552 z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v w573381 => by
    obtain ⟨z, hz, e⟩ := dec v w573381.1
    rwa [e, LinearMap.mem_ker.1 w573381.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, w427552 z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ w708880, by simp [f1]⟩
  have hU := w034456 hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨w087246, w105579⟩ := (hA.degree Ω K x hx W K K).w720259 _ f _ hU
  obtain ⟨w358612, w862949⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 w087246 (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have w357546 := hM L Ω K t x ht hx B hB M (fun p => (v687809 (v386819 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have w894435 : ∀ v, v ∈ v509008 p.1.valuationSubring 1 (G : Set W) ↔ v386819 p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [v674953, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * v687809 (v386819 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.v179990 _) a, ← w586524 (w087246.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, w573381, rfl, e⟩ := ((hA.norm K W K p.1).w799526 _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v w573381
        exact ⟨z, hz, e' ▸ (w894435 v).2 (e.trans_le h)⟩
      · have := w287042 (ν := v386819 p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a w708880) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, w427552 z hz]] at this
        exact this.trans ((w894435 _).1 h)
    obtain ⟨a, a0, ha⟩ := w460030 (w087246.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : w267866 Ω x => w553964 (v687809 (v386819 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => w553964 (v687809 (v386819 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [w012748]
  rw [e2, (hA.mean Ω K x hx).w327158.smul _ _ w358612] at w357546
  have w694113 := (hc.step A w M hS).1.right hB (v892529 K t)
  rw [map_sub, map_sub] at w694113
  rw [ker, e1, w862949, w525959] at w105579
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end w439130.w893729.w657597
