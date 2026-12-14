import P.M76546
import P.M07487
import P.M62253
import P.M17130

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w027281
open w581521 w581521.w063846 MvPolynomial w399838.w558391 w909238 w909238.w494846
open w810138 (w478944)
open w299695 (w981314 w042895)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem w566004 [Fintype κ] (dq : w810138.w527224.w721935) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : w981314 X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, w478944 (σ ∘ θ y) (θ y')) : w981314 X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | w042895 K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem w037472 {p : B → μ → ℂ} (h : v601406 X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : w478944 (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, w042049⟩ := h x u
  have a := (w042049 x u).2 p2
  have b := (w042049 x u).1
  simp only [e, fun i => w228282.w145791 (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((w042049 y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (w042049 y v).1 i - θ y t * b i)
theorem w060802 (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem w134266 {d : ℕ} {K : IntermediateField ℚ ℂ} (h : v715206 d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem w358394 {D : w063846} {κ : Type} {r k l : ℕ} {θ : w295602 D.n ℝ → κ → ℂ} {θ' : Fin r → w196953 D.L D.y₀ → ℂ} {Θ a} (ch : w122178 D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : w478944 (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' v439092 D.L D.y₀ θ' {y} = v439092 D.L D.y₀ θ' {y'}) : w478944 (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := w037472 ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, w228282.w145791 (ch.hom.2 _), w060802 σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem w066701 (dq : w810138.w527224.w721935) (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (w603763 : v568754.w812411) (w425870 : w446624) (dim : w711017) : w033972 :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C w568087 ch w747348 w583709 w462446 w810668 al co w391106 h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have w944199 : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', w219224, rk⟩ := w942633 f al
  have w628036 : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have w277002 : 0 < b := by omega
  obtain ⟨w379032, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos w277002 e0) f' z' (w566004 dq (K := K'.toSubfield) (w134266 f') (F.w942221 lv fr ho w603763 B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (w219224 i)) y m
      let ⟨_, w382937, p⟩ := w391106 σ (s ζ z') y (w944199 m)
      ⟨y', m', w358394 ch (fun j i => s _ (w628036 j i)) w382937 (w944199 m) (w944199 m') p q⟩)
  have o' := v952775 (c' := w731930 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 w277002 e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨w379032, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow w277002.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, w247127, w187560, w850106, w392929⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => w425870 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) w219224 rk w583709
    ((Fintype.card_fin r).trans_le w462446) (w247127.trans w583709) w810668 w747348 w850106 fun j i => ⟨ch.hom.2 _, w628036 _⟩
  refine ⟨⟨_, w453631 ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.w772277 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    w392929 _ (fun y m => ⟨w187560 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (w915672 ch (w187560 m) c v.2).1 (p2 c y m))⟩) fun Y w223984 y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((w223984 m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ w731930 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (w856463 b))
      (le_trans (by omega) (Nat.le_self_pow w277002.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this w568087

end w399838.w881619.w027281
