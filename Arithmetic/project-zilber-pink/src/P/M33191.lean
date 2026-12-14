import P.M75109

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w581521.L w892357 w810138.F w014075 MvPolynomial Module
open w810138 (w478944)
open w228282 (w143928.mono w143928.v873474)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem v418731 {t : Set ℂ} (ht : t.Finite) (h : t ⊆ w340002) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, w694113⟩ := w228282.w279180 ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, w228282.w556295.1 (w694113 ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem w682751 {S S' : w014075} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, w228282.Over w340002 f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ w340002 ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → v089376 S.X S.θ σ p p₁ → v089376 S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨w747348, w583709, c', w090228, e'⟩
  refine (r2 p₁ a2 p₁' w583709 _ _ (inv_ne_zero c0) (inv_ne_zero w090228)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ w090228]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' w747348 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem v302180 {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem w357994 {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : w478944 (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : w478944 u u' ∧ w478944 v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}
def w161820 (𝔲 : w228282.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := w496948 l x ∧ w228282.v482476 g 𝔲 ≤ l.1 ∧ w228282.v460018 l.1 x.1 ⊆ w228282.v460018 (w228282.w240665 𝔲 x.1) x.1 ∧
  B.E.v460018 l.2 (B.v687841 x) ⊆ B.E.v460018 (B.E.v804134 (B.v687841 x)) (B.v687841 x) ∧ w228282.w457948 l.1 x.1 + B.E.w457948 l.2 (B.v687841 x) = n
variable (a : w481439) (x₀ : w037870) (w749342 : w432984)
include a x₀ w749342
theorem w707494 {γ : w810138.w467740 (g + r)} (i : w228282.w419489 γ) {δ : w473129 B.D.n} (d : δ ∈ B.D.w499190 3) :
    (∀ x ∈ B.X r, v481252 γ δ x ∈ B.X r ∧ B.E.sd (B.v687841 (v481252 γ δ x)) = B.E.sd (B.v687841 x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, w117227 l N → w117227 l' N) ∧ ∀ n, ∀ x ∈ B.X r, w161820 𝔲 n l x → w161820 𝔲 n l' (v481252 γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (w749342 g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact w401811 x₀ e ((B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, w915672, w905775⟩ := t2 l
  refine ⟨l', w915672, fun n x h ⟨g1, g2, w731638, w969539, w120277⟩ => ?_⟩
  obtain ⟨-, u1, w780697⟩ := w228282.w120770 a.G a.l i c1
  obtain ⟨-, -, w991243, u4⟩ := w780697 _ h.1
  have w801816 := ((w228282.w120770 a.G a.l i (w228282.w905032 a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := w230670 x₀ e g1.2
  have w490815 := (w230670 x₀ e (w115923 (w958473 g1.2.1))).2.1
  refine ⟨(w905775 x g1).1, u1 _ g2, w991243.ge.trans ((Set.image_mono w731638).trans w801816.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← w490815]; exact Set.image_mono w969539
  · rw [(t1 x h).2, c2, v2, ← w120277]; exact congrArg (· + _) u4
theorem w339323 (w293067 : w257035) (w379032 : w930873) {𝒯} (w841755 : w228282.w521616 g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, w161820 𝔲 n l x → w117227 l N → ∃ l' ∈ 𝒩, ∃ z ∈ w059429 M {x}, w161820 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := w293067 g r B
  choose 𝒩 n1 w570428 using fun p : w473129 B.E.n × B.D.w498032 => (w379032 g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := w841755.fin
  obtain ⟨T, t1, t2⟩ := v302180 (w912113 x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : w810138.w467740 (g + r)) (i : w228282.w419489 γ) δ d => (w707494 (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ w749342 i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h w113447 sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, w780697⟩ := w707494 (𝔲 := 𝔲) a x₀ w749342 i d
  obtain ⟨l₁, s1, s2⟩ := w780697 l
  obtain ⟨g1, g2, w731638, w969539, w120277⟩ := s2 n x h w113447
  obtain ⟨l₂, w066881, w747348, w583709, w462446, w810668, w623347⟩ := (w570428 p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', w087246, w105579, w358612⟩ := (hG γ i).2
  obtain ⟨δ', w862949, w343697, w330112⟩ := t2 δ d
  have i' := w228282.w208700 a.l w105579
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨w087246, w862949⟩, Set.mem_biUnion m w066881⟩, rfl⟩, _, ⟨_, w358612, _, w330112, x, rfl, (w873907 a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem w343697) l₂ n _ (u1 x h).1 ⟨w462446, w623347 _ g2, w810668.le.trans w731638, by rw [w583709]; exact w969539, ?_⟩⟩
  rw [w583709, ← w120277, le_antisymm (w228282.w177861 w747348 _) ((w228282.w875499 a.l g1.1 w462446.1 w810668.ge).trans (w228282.w177861 inf_le_right _))]

omit w749342 in
set_option maxHeartbeats 800000 in
theorem w786984 (w883369 : w234091.w792789) (w314679 : w399875.w191386) : w832181 := by
  classical
  intro w391106 w749342 w293067 l1 w379032 w544947 al mk sl S g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (al g) (mk S g)) (w143928.v873474 (sl S g) (w143928.v873474 (a.b.w043067 g) (a.b.w817102 g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : w529675 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have w652000 : ∀ (b : w529675 g M), ∀ x ∈ b.B.X b.r, (f b).v657442.sd x + finrank ℚ b.𝔲 = w457948 (w240665 b.𝔲 x) x := fun b x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : w529675 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ w059429 M {p}, x ∈ b.B.X b.r ∧ w457948 (w240665 b.𝔲 x) x = w457948 (w240665 b.𝔲 p) p ∧
      w228282.w457948 (w228282.w240665 b.𝔲 x.1) x.1 = w228282.w457948 (w228282.w240665 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.v687841 x) = b.B.E.sd (b.B.v687841 p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.v413950 c p → b.v413950 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := w228282.w822929 a.l u
    have d := w912113 x₀.lv _ h3 v
    have t := (w707494 (𝔲 := b.𝔲) a x₀ w749342 i d).1 p hp
    exact ⟨t.1, (w031880 w749342 l1 b.𝒟.symm i d hp).2.2, ((w228282.w120770 a.G a.l i (w228282.w905032 a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      w401811 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (w167992 a b.𝒟.symm i) (w856044 x₀ w314679 d)⟩
  have w321856 : ∀ (b : w529675 g M) (σ : ℂ ≃+* ℂ) p p₁, σ (w810138.ex (1 / (2 * M ^ 2))) = w810138.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      v089376 (b.B.X b.r) (b.θ S) σ p p₁ → w228282.w457948 (w228282.w240665 b.𝔲 p₁.1) p₁.1 = w228282.w457948 (w228282.w240665 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ w617143 w020316 ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := w357994 (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [w228768, map_mul] at h; exact h) (b.𝒟.v164908 h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.w913482 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ w617143).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := w228282.v974137.w090634 a.l (D := b.𝒟) (am _ _ _) h1.1
    have w694113 := w228282.v974137.w090634 a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, w838305⟩ := (S.C b.B.D).ex M σ M0 h3 w020316
    obtain ⟨y, w, m1, w066881⟩ := x1 _ h1.2
    obtain ⟨-, w223984, s, s0, y2⟩ := w838305 _ _ _ m1 w066881
    obtain ⟨s', w906271, w501625⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y w223984 _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero w906271 (inv_ne_zero s0), by
      rw [y2, w501625, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨w694113.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, w401811 x₀ (((x₀.lv _ M).1 δ).1 d).1 w223984, (w391106 S _ σ _ _ _ m1).1]⟩
  let J := {l : b.B.L b.r × ℕ // ∃ x, w161820 b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 w271382 w200115 w056375 t E' e' h s1 s2 R w624511 w886459 using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ w059429 M {p}, ∃ x' ∈ w059429 (B := b.B.up (h j)) M {p'}, w812906 j.1.1 (w271382 j) (t j) x x' ∧ w161820 b.𝔲 j.1.2 j.1.1 x
  have w471237 : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ w059429 M {p}, w161820 b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', w884074 rfl, w, v⟩
  have w586492 : ∀ p ∈ b.B.X b.r, w161820 b.𝔲 (finrank ℚ b.𝔲) (w228282.v482476 g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := w396689 n.2
    have z : finrank ℝ ↥(w398963 (⊥ : w508236 b.B.E.n) ⊓ b.B.E.pp (b.B.v687841 p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (w954655.trans (finrank_bot _ _)).le
    have m := (((a.l.w556812 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, w228282.w208748 le_sup_right _, w965465 bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (w810138.w300491 (g + b.r)) + finrank ℝ (w295602 b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, w586492 p₀ hp₀⟩, fun p hp => w471237 _ p hp p (w884074 rfl) (w586492 p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, w731638, w969539, -⟩
    refine ⟨(w886459 j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨w253539, w223984, -⟩ := inv b p hp x u
    have y2 : w457948 (w240665 (w200115 j) x') x' = w457948 (w240665 (w200115 j) p') p' := (inv ⟨_, _, w056375 j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have w501625 : _ + finrank ℚ (w200115 j) = w457948 (w240665 (w200115 j) p') p' := w652000 ⟨_, _, w056375 j, b.B.up (h j)⟩ p' hp'
    have w822701 := w652000 b p hp
    have w372155 := (w544947 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have w556408 := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x w253539)).1).2.2.2.1 fun z q => ⟨w731638 q.1, w969539 q.2⟩
    have w620099 := (s2 j x g1).2.1
    have w273586 := w624511 j
    show (f ⟨_, _, w056375 j, b.B.up (h j)⟩).v657442.sd p' + (R j).lam ≤ (f b).v657442.sd p
    omega
  · obtain ⟨t₁, t1, t2, w823203⟩ := w682751 (R j).cl
    obtain ⟨ζ, w617143, w020316⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, w209388, w574720⟩ := v418731 ((((t1.insert ζ).insert (w810138.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (w228282.w556295.2 (bs _).2) (Set.insert_subset (w228282.w556295.2 (bs _).2)
        (Set.insert_subset (w228282.w005768 M0) (Set.insert_subset (w228282.w556295.2 w617143) t2))))
    refine ⟨ξ, w209388, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, w731638, w969539, w120277⟩ c1 c2
    have w251368 := w574720 σ hσ
    simp only [Set.forall_mem_insert] at w251368
    obtain ⟨w640571, w763863, w678004, w513169, w251368⟩ := w251368
    obtain ⟨y, u', y', v', w'⟩ := (w886459 j _ c1.2.1 _ c2.2.1).1 (w823203 σ w251368 _ _ _ _ ((w886459 j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨w277002, -, w747348, w583709, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : w228282.w457948 (w228282.w240665 (w200115 j) x'.1) x'.1 = w228282.w457948 (w228282.w240665 (w200115 j) p'.1) p'.1, -, w560602 : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, w056375 j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, w462446 : w228282.w457948 (w228282.w240665 (w200115 j) y'.1) y'.1 = w228282.w457948 (w228282.w240665 (w200115 j) p₁'.1) p₁'.1, -, w810668 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, w056375 j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (w321856 b σ _ _ w678004 w763863 c1).1
    obtain ⟨d2 : w228282.w457948 (w228282.w240665 (w200115 j) p₁'.1) p₁'.1 = w228282.w457948 (w228282.w240665 (w200115 j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      w321856 ⟨_, _, w056375 j, b.B.up (h j)⟩ σ _ _ w678004 w640571 c2
    obtain ⟨m, hm⟩ := (w020316 σ w513169 p hp).2 _ c1
    have w485701 := (w391106 S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨w694113, w033666, -⟩ := a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have w574061 := (s2 j x g1).1.w796677 a.l (s2 j y w'.1).1
    have w727708 := w.2.2.1.w796677 a.l w'.2.2.1
    have w586233 : _ ≤ w228282.w457948 (_ ⊓ w228282.w240665 b.𝔲 x.1) x.1 := w228282.w875499 a.l g1.1 ((ad b x a0).1.w831843 a.l) w731638
    have f1 := (w544947 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (w544947 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have w207706 := w975437 x₀ g1.2 (w115923 (w958473 g1.2.1)) w969539
    have w816711 := w098722 g1.2 w'.1.2.1
    have w337210 := w098722 w'.1.2 g1.2.1
    exact ⟨((a.l.w077218 g b.r _ _ w'.1.1).2.2.2.1 (w228282.w240665 b.𝔲 y.1) ((ad b y w277002).1.w831843 a.l)).2.2.2.1.2 (by omega),
      w321958 x₀ w'.1.2 (w115923 (w958473 w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, w570428⟩ := (w379032 g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := w594553 a g b.r N c
    obtain ⟨N₂, h2⟩ := w827593 x₀ w314679 w883369 b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := w339323 (𝔲 := b.𝔲) (B := b.B) a x₀ w749342 w293067 w379032 (a.b.w860498 g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have w623488 : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (w810138.w300491 (g + b.r)) + finrank ℝ (w295602 b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨w623488.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, w731638, w969539, w120277⟩ id
    obtain ⟨n, l, w456038, w475049, w303567⟩ : ∃ n l, j.1.2 < n ∧ w161820 b.𝔲 n l x ∧ w117227 l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, w056375 j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, w066881, w894543, w258653, w743280⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (w056375 j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 w731638 n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, w066881, w894543, w969539, rfl⟩, w228282.w622667 w743280 (by omega),
          w570428.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, w066881, w894543, w258653⟩ := h2 _ _ _ _ g1.2 w969539 w.2.2.2.1 w.2.2.2.2 w570428 i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, w731638, w066881, rfl⟩, w228282.w622667 n1 (by omega),
          w258653.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, w066881, w894543⟩ := f2 n l x (inv b p hp x u).1 w475049 w303567
    exact ⟨⟨(l', n), z, w894543⟩, w623488.mem_toFinset.2 ⟨m1, w894543.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, w456038, w471237 ⟨(l', n), z, w894543⟩ p hp z
        (w573963 a (Set.singleton_subset_iff.2 hp) (w253176 (Set.singleton_subset_iff.2 u) w066881)) w894543⟩
end w175273
