import P.M88368
import P.M24552
import P.M23698
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835
open MvPowerSeries w581521.w397618 w581521.v169275 w581521.v974137.T
open w581521.w397618.w534253 hiding X ext

variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : w529675 m} {τ : w213904 T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem w263381 (h : m.w300491 V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.w082776 (T.ev x : T.R →+* ℂ) V (m.w321603 h.1) (m.w708764.1 a).2
theorem w481399 (h : m.w300491 V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.v657442 V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := v903378 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.w321603 h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem w199244 (h : m.w300491 V x) (v : V.valuation t.1 = 1) : m.w300491 V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.w617143 i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.w037928 c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem w059429 (K : w646443 m V Δ) (h : m.w300491 V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.w300491 V (t • η • x) := w199244 (((K η u).1.2 x).2 h) v
theorem w325534 (h : w929671 V Δ x f) (u : η ∈ Δ) : w929671 V Δ x (T.ρ η f) := fun g k t v => by
  rw [w001073, T.w067924, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem w202685 (G : w161820 m V p) (c : m.κ →₀ ℕ) (I : w529675 m) : v674267 m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.w583846 V c) (mul_mem (m.w643224 V _) (m.w236120 (h.2.gen.1 I)))
theorem w291290 {σ : Type} (τ : T.R →ₐ[w340002] MvPowerSeries σ ℂ) (h : ∀ i, w387077 V (τ (m.z i))) (a : f ∈ m.A V ⊤) : w387077 V (τ f) :=
  (w555594 (S := V.toSubring)).1 (m.w349825 (S := (v799669 σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ v799669 σ _ from τ.commutes c ▸ w500658 k) (fun i => show τ _ ∈ v799669 σ _ from w555594.2 (h i)) a)
theorem v343061 (h : m.v542217 w340002 x) (f : T.R) : T.ev x f ∈ w340002 := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ w340002 := m.w349825 (S := w340002.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ w340002 from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral w340002 (T.ev x f) := (m.w159352 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict w340002 fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem v481252 (w582664 : w456900) (G : w161820 m V p) (k : w082618 m V x I τ) (σ : w213904 T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, w387077 V (σ (m.z (I b)))) (f : T.R) : (w387077 V (τ f) → w387077 V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, w387077 V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (w555594 (S := V.toSubring)).1 (sub_mem (w555594.2 (i b)) (w500658 (k.1.1 _)))
  rw [w582664 T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨w396047 V.toSubring z i', fun h b => ?_⟩
  rw [w069834 z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => w335847 V (h a) (i' a _)
theorem w443571 (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : w213904 T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.v593690 j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.w868153, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.w868153 f) (τ : T.R →+* v071449 T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* v071449 T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, w075451, inv_smul_smul]
  · change (T.w868153 f).eval₂ (τ : T.R →+* v071449 T ℂ) _ = _
    rw [w929262 h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem v159054 (G : w161820 m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.v657442 V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.v657442 V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.w290733
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine w303184 ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.v509008 u (k n) (w905578 (w.toSubring.comap T.ι) (fun i => u.int (m.w772772 (g i).2 (m.w708764.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => w162671 ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end w581521.w243304.w339835
