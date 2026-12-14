import P.M34731
import P.M23159
import P.M89826
import P.M80413
import P.M87768
import P.M30391

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w581521.w933418 w128585
open w397618 (w534253 w057085 Is)
open w397618.w534253 (w644635 w652441 w735624 w584038 w230087 w288762 w524589 w185959 w448634 w929262 w279595)
namespace w778853
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} {o : w057085 T D} {m : T.w558391} {ε : m.κ ≃ Fin (C.r 3)} {W : w128585 D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : w295602 D.n ℝ} {u v : ℕ → w427199 D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem v073241 (m₀ : C.w180751 σ y y' u) (mk : C.w180751 σ x x' v) (l : w143928 M) (c : w217210 M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.w499190 M, ∃ w, C.w180751 σ (v089970 γ x) x' w ∧ w217210 L (w L) (u L) := by
  obtain ⟨u', mu, w542239⟩ := v308409 m₀
  obtain ⟨v', mv, w136914⟩ := v308409 mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', w429097, c'⟩ := w178232 mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, w731638, rfl, w289069⟩ := w355095 mv w429097
  obtain ⟨w, w383109, w507647⟩ := v308409 w429097
  refine ⟨γ, w257436.2 ⟨(w257436.1 w731638).1, w014140.2 ?_⟩, w, w383109, w014140.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (w136914 M l.1).1, ← mul_assoc, ← map_mul, ← w014140.1 (w289069 M l.1), w014140.1 c,
      w014140.1 (v105279 w429097 mu t (dvd_mul_right M L) c'), (w542239 M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (w542239 L p).1, ← mul_assoc, ← w014140.1 (v105279 w429097 mu t (dvd_mul_left L M) c'), (w507647 L p).1, one_mul]
theorem w536402 (h : W.w820043 y a z) (h' : W.w820043 y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem w606434 (h : W.w820043 y a z) (h' : W.w820043 y b w) : W.w820043 y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem w002804 : a ∈ W.v080436 M ↔ ∀ γ ∈ D.w499190 M, W.π (w277309 γ.1) a = a := by
  simp only [w128585.v080436, Subring.mem_iInf]
  rfl
theorem w060461 (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.v593690 j f → T.v593690 j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.v593690 j f → T.v593690 j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (w448634 Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, w929262 d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact w279595 _ j
  refine v163401 (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, w309973, dg, e⟩ := (T.w101846 _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.w101846 _).2 ⟨j, _, _, h j f w309973, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, w584038, w584038]⟩
  · obtain ⟨b, q⟩ := (T.w101846 _).2 ⟨j, _, _, h' j f w309973, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, w584038, w584038, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def w360340 (C : D.v410370) (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.w499190 N, 1 * o.mat g = w277309 γ.1 * 1 → g ∈ A) → ∀ x x' v, C.w180751 σ (v159054 1 (o.pr x)) (v159054 1 (o.pr x')) v →
    w217210 (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.w737117 σ Φ A x (s • x')
variable (w344057 : w445784 o m ε W ψ)
include w344057
theorem w916966 (h : a ∈ W.v080436 M) {G : T.G} {γ} (g : γ ∈ D.w499190 M) (e : o.mat G = w277309 γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := w344057.pi G⁻¹ a
  rw [inv_inv, w060461, e, w002485, w002804.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.w180751 σ y y' u) (hd : ∀ j f, T.v593690 j f → T.v593690 j (Φ f)) (mv : w360340 o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem w391106 (l : w143928 M) (h : a ∈ W.v080436 M) : W.w773707 σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, w309973, dg, w586492, e1, e2⟩ := (w344057.ev X a z).1 ev
  obtain ⟨A₁, w802905, a1⟩ := T.w955998 f
  obtain ⟨A₂, w538570, a2⟩ := T.w955998 g
  obtain ⟨N, w314287, hN⟩ := (o.op _).1 ((T.up _ w802905).2.1 _ w538570)
  obtain ⟨γ, w656176, w, w383109, w364621⟩ := v073241 m₀ mk l c (mul_pos three_pos w314287)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, w316940 w656176⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) w314287 (fun h δ w293545 e => by
    obtain ⟨δ', w377185, e'⟩ := w994164 (M := N) (w316940 w656176) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' w377185 (by rw [inv_inv, map_mul, map_mul, e', w060461, hG, e])) (G • X) X' w
      (by rwa [w221738, w221738, o.eqv, hG, w149260]) w364621
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← w735624, inv_inv, mul_assoc, mul_inv_cancel_left, w735624]).trans (by rw [T.w231077])
  have bot : ∀ f, f ∈ T.v062926 ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (w344057.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (w230087 w309973), hd _ _ (w230087 dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 w586492
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, w916966 w344057 h w656176 hG, w584038, w584038] at this
    rw [hΨ, ← w584038, ← w584038, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem w046201 (w456816 : v132643.w968467) (l : w143928 M) (h : a ∈ W.v080436 M) : ∃ A : Finset w340002, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.w180751 σ y y' u → w217210 M (u M) 1 → (∀ j f, T.v593690 j f → T.v593690 j (Φ f)) → w360340 o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, w309973, dg, e⟩ := (T.w101846 _).1 ⟨ψ a, rfl⟩
  obtain rfl | w586492 := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.w499190 M, 1 * o.mat g = w277309 γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', w697218]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, w086039]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [w060461, q, w002485]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, w747348, w583709⟩ := w456816 T D D o 1 C 3 m M w ⟨1, w150567⟩ three_pos dvd_rfl w344057.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.v593690 J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.v593690 J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, w288762 p q⟩) ⟨0, map_one (algebraMap w397618.w340002 T.R) ▸ w185959 1⟩ fun _ _ => ⟨j, w230087 dg⟩
  obtain ⟨J, w117276⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 w586492
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 w117276 h0
  have w396367 : ∀ f, T.v593690 j f → T.v593690 (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ w288762 (w288762 p w117276) (w524589 (w288762 dg w117276) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 w586492)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero w586492 h0) (pow_ne_zero _ (mul_ne_zero w586492 h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.v062926 A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((w344057.is.1.w499190 g).2 ⟨γ, w912113 l.2 p, q⟩)]
  have d1 := w396367 f₀ w309973
  have d2 := w396367 g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have w511031 : f ∈ T.v062926 A := fun t ⟨γ, p, q⟩ => w644635 (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, w916966 w344057 h p ((one_mul _).symm.trans (q.trans (mul_one _))), w584038, w584038] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := w583709 _ f w511031 d1
  obtain ⟨Q, w087246, w105579⟩ := w583709 _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := w652441 fun X' => by
    obtain ⟨u', mu, -⟩ := v308409 m₀
    obtain ⟨x₁, v', w998745, -⟩ := w178232 mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, w486881, -⟩ := v308409 w998745
    have w823203 := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, w321856⟩ := v073241 m₀ w486881 ⟨three_pos, dvd_rfl⟩
      (w917721 (C.wf _ _ _ _ w486881).2.2.1 (w125699 (C.wf _ _ _ _ m₀).2.2.1)) w823203
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [w221738, w221738]) w321856
    obtain ⟨-, -, ρ, w873201, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (w917721 (v105279 mk m₀ w823203 (dvd_mul_left M 3) w321856) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((w747348 I).2.2 X').1
      rw [((w747348 I).2.2 X).2, ((w747348 I).2.2 X').2, w221738, w221738, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have w456038 := (hd _ _ d1 t X').symm.trans ((ht f w511031).trans (p2 ▸ w905297 p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have w475049 := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (w105579 ▸ w905297 w087246 σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * w456038 - T.ev X' f * w475049)
  have w694113 := congrArg (T.ext Φ) e2
  have w033666 := congrArg T.ι key
  rw [map_mul, w584038, w584038, ← hΨ] at w694113
  rw [map_mul, map_mul, ← w694113, ← e2, mul_right_comm] at w033666
  exact mul_right_cancel₀ ((map_ne_zero_iff _ w644635).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ w644635).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) w033666)
end w778853
end w581521.w167885
