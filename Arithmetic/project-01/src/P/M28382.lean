import P.M93984
import P.M80491

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext
namespace w675311.B.w886707
open w675311.w711550 hiding v537254 norm w996667
theorem nz {N : ℕ} {A K : Type} [CommRing A] [Field K] {ψ : A →+* K} {z : Fin N → K} {f : v288669 N A} (h : eval₂ ψ z f ≠ 0) : f ≠ 0 := fun e => h (by rw [e, eval₂_zero])
section
variable {σ : v088177} {A k J J' : Type} [CommRing A] [Field k] (P P₂ : w689945 σ A) (φ : A →+* k) (x : Fin σ.N' → k)
theorem w118672 (o : v119115) [Fintype J'] {G' : J' → v288669 σ.N' A} (w002935 : w128340 (σ.r * σ.n) σ.d' 0 0 G')
    (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧ ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (hom₂ : ∀ β, (P₂.h β).IsHomogeneous σ.e ∧ (P₂.u β).IsHomogeneous σ.e ∧ ∀ i, P₂.ψ β i (σ.l β i) = P₂.h β ∧ ∀ j, (P₂.ψ β i j).IsHomogeneous σ.e) (on : w662836 (gen G') φ x)
    (V : ∀ (f : v288669 σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, w662836 (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, P.h β ≠ 0 → eval₂ φ x (P.h β) ≠ 0) (w664646 : ∀ β, P₂.h β ≠ 0 → eval₂ φ x (P₂.h β) ≠ 0)
    (w341874 : ∀ β β', P.h β ≠ 0 → P₂.h β' ≠ 0 → ∀ w : Fin σ.r × Fin σ.n → _, (∀ a j, w269440 φ x (w a) (G' j) = 0) → P₂.v489398 φ β' x w = P.v489398 φ β x w) : w379608 G' P P₂ := by
  intro K _ ψ z w438876 β β' h h' w hw
  have cr := o.cramer
  obtain ⟨ι, κ, g, -, h4⟩ := w002935.2.1 K ψ z w438876
  rw [eval₂_mul, mul_ne_zero_iff] at h4
  obtain ⟨μ₀, -, w004267, -⟩ := w256058.v761929 (Matrix.of fun r s => eval₂ ψ z (pderiv s (G' (ι r)))) κ
    (fun h0 => h4.2 ((RingHom.map_det (eval₂Hom ψ z) _).trans h0)) rfl (fun j s => eval₂ ψ z (w627130 (G' ∘ ι) κ j (X s))) _ h4.2
    (fun j => funext fun r => (w122212 ψ z cr (G' ∘ ι) κ j (G' (ι r))).trans
      ((congrArg (eval₂ ψ z) ((cr _ _ A (G' ∘ ι) κ j).2.1 r)).trans (eval₂_zero _ _)))
    fun j i hi => by
      rw [(cr _ _ A (G' ∘ ι) κ j).2.2.1 i hi]
      split_ifs
      exacts [rfl, eval₂_zero _ _]
  refine w222759 (fun μ => ?_) fun a => (w004267 (w a)).2 (funext fun r => hw a _ (Ideal.subset_span ⟨ι r, rfl⟩))
  obtain ⟨_, _, can⟩ := w002935.2.2
  obtain ⟨v, _, v1, v2, -⟩ := can.2 k φ x on.1 on.2
  have e := w341874 β β' (nz h) (nz h') (fun a i => eval₂ φ x (w627130 (G' ∘ ι) κ ((μ₀ ∘ μ) a) (X i))) fun a j => (w122212 φ x cr _ κ _ _).trans
    (Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl)))
      (((((o.gen _ A J' G').1 k φ x).2 on).2 _ v ⟨v1, v2⟩).2.2 (Fin.cons j ι) (Fin.cons (μ₀ (μ a)) κ)))
  have w902915 := fun β => w563340 P β (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => w002935.1 _) (hom β).1 (hom β).2.1 fun i => ((hom β).2.2 i).2
  have w776488 := w563340 P₂ β' (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => w002935.1 _) (hom₂ β').1 (hom₂ β').2.1 fun i => ((hom₂ β').2.2 i).2
  refine (w782325 P₂ ψ β' z (G' ∘ ι) κ (μ₀ ∘ μ) cr).trans (Eq.trans ?_ (w782325 P ψ β z (G' ∘ ι) κ (μ₀ ∘ μ) cr).symm)
  rw [w782325 P₂ φ β' x _ _ _ cr, w782325 P φ β x _ _ _ cr, div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ (w664646 β' (nz h')))
    (by rw [eval₂_pow]; exact pow_ne_zero _ (val β (nz h))), ← eval₂_mul, ← eval₂_mul, ← sub_eq_zero, ← eval₂_sub] at e
  rw [div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ h') (by rw [eval₂_pow]; exact pow_ne_zero _ h), ← eval₂_mul, ← eval₂_mul,
    ← sub_eq_zero, ← eval₂_sub]
  exact V _ _ ((w776488.mul ((hom β).1.pow _)).sub ((w902915 β).mul ((hom₂ β').1.pow _))) e K ψ z w438876
theorem v537254 (o : v119115) [Fintype J] {G : J → v288669 σ.N A} {G' : J' → v288669 σ.N' A} {y : Fin σ.r → Fin σ.N → k} {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d)
    (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧ ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (w511153 : ∀ (K : Type) [Field K] (ψ : A →+* K) z, w662836 (gen G') ψ z → ∃ β, eval₂ ψ z (P.h β) ≠ 0)
    (V : ∀ (f : v288669 σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, w662836 (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, P.h β ≠ 0 → eval₂ φ x (P.h β) ≠ 0 ∧ ∀ i, P.v749107 φ β x i = (y i (σ.l β i))⁻¹ • y i) (hy : ∀ i j, eval₂ φ (y i) (G j) = 0) (sf : w379608 G' P P) : w039318 G G' P := by
  have one : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i, eval₂ ψ z (P.h β) ≠ 0 → P.v749107 ψ β z i (σ.l β i) = 1 := fun ψ z β i h => by
    rw [w689945.v749107, ((hom β).2.2 i).1, div_self h]
  have ev : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i j, eval₂ ψ z (P.h β) ≠ 0 →
      eval₂ ψ z (aeval (P.ψ β i) (G j)) = eval₂ ψ z (P.h β) ^ d * eval₂ ψ (P.v749107 ψ β z i) (G j) := fun ψ z β i j h => by
    rw [← w744651.w443571 ψ _ _ (hG j)]
    refine (eval₂Hom_bind₁ ψ z (P.ψ β i) (G j)).trans (congrArg (eval₂ ψ · (G j)) (funext fun t => ?_))
    exact (mul_div_cancel₀ _ h).symm
  refine ⟨hom, fun K _ ψ z w438876 => ⟨w511153 K ψ z w438876, fun β h => ⟨fun i => ((o.gen _ A J G).1 K ψ _).1.2
    ⟨fun e => one_ne_zero ((one ψ z β i h).symm.trans (congrFun e _)), fun j => ?_⟩, fun β' h' => ⟨fun i => ⟨P.v749107 ψ β' z i (σ.l β i), funext fun j => ?_⟩,
      sf K ψ z w438876 β β' h h'⟩⟩⟩⟩
  · refine (mul_eq_zero.1 ((ev ψ z β i j h).symm.trans (V _ _ ((hG j).aeval _ ((hom β).2.2 i).2) ?_ K ψ z w438876))).resolve_left (pow_ne_zero _ h)
    rw [ev φ x β i j (val β (nz h)).1, (val β (nz h)).2, w744651.w443571 φ _ _ (hG j), hy, mul_zero, mul_zero]
  · have e : ∀ {K : Type} [Field K] (ψ : A →+* K) z, eval₂ ψ z (P.h β) ≠ 0 → eval₂ ψ z (P.h β') ≠ 0 →
        (eval₂ ψ z (P.ψ β' i j * P.h β - P.ψ β' i (σ.l β i) * P.ψ β i j) = 0 ↔ P.v749107 ψ β' z i j = P.v749107 ψ β' z i (σ.l β i) * P.v749107 ψ β z i j) :=
      fun ψ z a b => by
        rw [eval₂_sub, eval₂_mul, eval₂_mul, sub_eq_zero, w689945.v749107, w689945.v749107, w689945.v749107, div_mul_eq_mul_div, div_left_inj' b, ← mul_div_assoc,
          eq_div_iff a]
    refine (e ψ z h h').1 (V _ _ (((((hom β').2.2 i).2 j).mul (hom β).1).sub ((((hom β').2.2 i).2 _).mul (((hom β).2.2 i).2 j)))
      ((e φ x (val β (nz h)).1 (val β' (nz h')).1).2 ?_) K ψ z w438876)
    have t := one φ x β i (val β (nz h)).1
    simp only [(val β (nz h)).2, (val β' (nz h')).2, Pi.smul_apply, smul_eq_mul] at t ⊢
    linear_combination -((y i (σ.l β' i))⁻¹ * y i j) * t
end
variable {k E L J : Type} [Field k] [Field E] [Field L] [Algebra E L] [Algebra k L] {σ : v088177} {p : ℕ} {G' : J → v288669 σ.N' E} {P : w689945 σ E}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} (h : w786285 G' P x D ω z)
include h
theorem v563462 {c : Fin σ.N'} (hc : z c ≠ 0) : w786285 G' P x D ω ((z c)⁻¹ • z) := by
  have c0 : (z c)⁻¹ ≠ 0 := inv_ne_zero hc
  have sc : ∀ {f : v288669 σ.N' E} {d}, f.IsHomogeneous d → aeval ((z c)⁻¹ • z) f = (z c)⁻¹ ^ d * aeval z f := w744651.w443571 (algebraMap E L) _ z
  have q : ∀ {f : v288669 σ.N' E} β, f.IsHomogeneous σ.e → aeval ((z c)⁻¹ • z) f / aeval ((z c)⁻¹ • z) (P.h β) = aeval z f / aeval z (P.h β) := fun β t => by
    rw [sc t, sc (h.hom β).1, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
  refine ⟨h.w002935, ⟨smul_ne_zero c0 h.w630204.1, fun f d t => ?_⟩, ?_, h.pos, h.hom, h.cover, fun β n => ?_⟩
  · rw [sc t, mul_eq_zero_iff_left (pow_ne_zero _ c0)]
    exact h.w630204.2 f d t
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c0]
    exact h.top
  · rw [show P.v749107 (algebraMap E L) β ((z c)⁻¹ • z) = P.v749107 (algebraMap E L) β z from funext fun i => funext fun j => q β (((h.hom β).2.2 i).2 j),
      q β (h.hom β).2.1, sc (h.hom β).1]
    exact ⟨mul_ne_zero (pow_ne_zero _ c0) (h.val β n).1, (h.val β n).2⟩
theorem w996667 (o : v119115) [CharZero E] [Fintype J] {c : Fin σ.N'} (zc : z c = 1) {η : Fin σ.r × Fin σ.n → L} (w279451 : IsTranscendenceBasis E η)
    (kill : ∀ u e, D (.inr u) (algebraMap E L e) = 0) (du : ∀ u v : Fin σ.r × Fin σ.n, D (.inr u) (η v) = if u = v then 1 else 0)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → L) (hw : ∀ a j, w269440 (algebraMap E L) z (w a) (G' j) = 0) :
    ∃ t, ∀ (P : w689945 σ E) x, w786285 G' P x D ω z → ∀ β, P.h β ≠ 0 → P.v489398 (algebraMap E L) β z w = t := by
  choose D' hD using fun u => w107538 (w := w u - w u c • z) o h.w002935.1 h.w630204 zc (by simp [zc]) h.top fun j => by
    rw [w434880 _ _ _ _ (h.w002935.1 j), hw, (w865105 o h.w002935.1 h.w630204).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero, mul_zero, sub_zero]
  refine ⟨ω * (Matrix.of fun u v : Fin σ.r × Fin σ.n => D' u (η v)).det, fun P x h β n => ?_⟩
  rw [← (h.val β n).2.2, mul_assoc, mul_comm (Matrix.det _), ← Matrix.det_mul, w326862]
  refine congrArg (fun M : Matrix _ _ L => _ * M.det) (Matrix.ext fun u v => Eq.trans ?_ (w711550.exp o w279451 (fun u => up (D (.inr u)) (kill u)) du (D' u) _))
  rw [w689945.v749107, Derivation.leibniz_div, v113546 _ (hD u), v113546 _ (hD u), w434880 _ _ _ _ (h.hom β).1, w434880 _ _ _ _ (((h.hom β).2.2 _).2 _)]
  simp only [Matrix.of_apply, smul_eq_mul]
  ring
end w675311.B.w886707

namespace w675311.B
open w886707 in
theorem w466314 : w639336 → w727812 := by
  intro w557745 k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z₀ w628036 hp₀ hq₀
  have o := w557745.tov119115
  have := RingHom.charZero (algebraMap k ℂ)
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hp₀.w630204.1
  obtain ⟨z, zc, hp, hq⟩ : ∃ z : Fin N' → L, z c = 1 ∧ w786285 G' P x D ω z ∧ w786285 G' P₂ x₂ D ω z := ⟨_, inv_mul_cancel₀ hc, v563462 hp₀ hc, v563462 hq₀ hc⟩
  clear hp₀ hq₀
  have w341874 := w996667 hp o zc ga.basis (fun u t => by
    rw [((o.w643805 k L).2.2 E).2 p τ δ hb.basis hb.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl)))
    fun u v => (ga.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  obtain ⟨T₁, f₁, h₁⟩ := o.w780749 _ _ _ _ _ E _ G' hp.w002935
  obtain ⟨T₂, f₂, h₂⟩ := w676888.nz (fun J _ F f h => (o.sat N' E (gen F)).2.2.2.2.1 f fun k _ φ x t => h k φ x (((o.gen _ E J F).1 k φ x).1.1 t))
    (F₀ := G') (H₀ := P.h) fun K _ φ w t => hp.cover K φ w (((o.gen _ E _ G').1 K φ w).1.2 t)
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A τ₁ y₁ G₁ w315772 P₁ P₃ _ sub _ _ g1 g2 w731638 w969539 => ?_⟩
  have i : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have s : T₁ ∪ T₂ ⊆ Set.range (A.val : A →+* E) := fun t m => ⟨⟨t, sub m⟩, rfl⟩
  generalize (A.val : A →+* E) = ι at i s g1 g2 w731638 w969539
  have w002935 := h₁ A ι w315772 i (Set.subset_union_left.trans s) g2
  subst g1 g2 w731638 w969539
  have on := w711550.w865105 o hp.w002935.1 hp.w630204
  have w646542 : ∀ {f : v288669 N' A}, f ≠ 0 → map ι f ≠ 0 := fun h e => h (map_injective ι i (e.trans (map_zero _).symm))
  have hm : ∀ (Q : w689945 ⟨N, n, d, N', d', r, q, e', l, S⟩ A) x, w786285 (w910061 ι w315772) (Q.w910061 ι) x D ω z → ∀ β, (Q.h β).IsHomogeneous e' ∧ (Q.u β).IsHomogeneous e' ∧
      ∀ i, Q.ψ β i (l β i) = Q.h β ∧ ∀ j, (Q.ψ β i j).IsHomogeneous e' := fun Q _ hp β => ⟨.of_map i (hp.hom β).1, .of_map i (hp.hom β).2.1,
    fun t => ⟨map_injective ι i ((hp.hom β).2.2 t).1, fun j => .of_map i (((hp.hom β).2.2 t).2 j)⟩⟩
  have V := fun f t (hf : IsHomogeneous f t) (u : eval₂ ((algebraMap E L).comp ι) z f = 0) =>
    w557745.w018069 _ _ A E _ ι w315772 f i w002935.2.1 ((hp.w630204.2 _ t (hf.map ι)).2 ((eval₂_map ι z _ f).trans u))
  have sf : ∀ (Q : w689945 ⟨N, n, d, N', d', r, q, e', l, S⟩ A) x, w786285 (w910061 ι w315772) (Q.w910061 ι) x D ω z → w379608 w315772 P₁ Q := fun Q x' hq =>
    w118672 P₁ Q ((algebraMap E L).comp ι) z o w002935 (hm _ _ hp) (hm _ _ hq)
      (((o.gen _ A _ w315772).1 L _ z).1.2 ⟨on.1, fun j => (eval₂_map ι z _ _).symm.trans (on.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩) V
      (fun β t => (eval₂_map ι z _ _).symm.trans_ne (hp.val β (w646542 t)).1) (fun β t => (eval₂_map ι z _ _).symm.trans_ne (hq.val β (w646542 t)).1) fun β β' t t' w hw =>
        (w341874 w fun u j => (w711550.w081045 _ z _ ι _).trans (hw u j)).elim fun _ ht =>
          ((w711550.w008630 _ β' z Q ι w).symm.trans (ht _ _ hq β' (w646542 t'))).trans ((w711550.w008630 _ β z P₁ ι w).symm.trans (ht _ _ hp β (w646542 t))).symm
  exact ⟨w002935, v537254 P₁ ((algebraMap E L).comp ι) z o (y := x) (fun j => .of_map i (w628036.w002935.1 j)) (hm _ _ hp)
    (fun K _ ψ w t => h₂ A ι i (Set.subset_union_right.trans s) w315772 P₁.h (fun _ => rfl) (fun _ => rfl) K ψ w (((o.gen _ A _ w315772).1 K ψ w).1.1 t)) V
    (fun β u => ⟨(eval₂_map ι z _ _).symm.trans_ne (hp.val β (w646542 u)).1, fun t => (congrFun (w711550.w362726 _ β z P₁ ι) t).symm.trans ((hp.val β (w646542 u)).2.1 t)⟩)
    (fun t j => (eval₂_map ι _ _ _).symm.trans ((w628036.on t).2 _ (Ideal.subset_span ⟨j, rfl⟩))) (sf _ _ hp), sf _ _ hq⟩
end w675311.B
