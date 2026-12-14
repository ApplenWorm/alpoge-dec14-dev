module
public import P.M29482

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace w461327.A
noncomputable section

theorem v484508 {p : ℕ} [Fact p.Prime] (M : w892617 p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem v807956 : Loc := by
  intro O p A _ f _ w911673 hf P s m δ μ ρ w239012 Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨w399631, w514551, -⟩ := w048805 w911673
  have w962180 : ∀ Q ∈ insert P s, w623087 O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have w490815 : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => w871141 w239012 (w962180 Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => w740787 (θ := 0) w804636 (w490815 Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := w630204 (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (w381392 w911673 w239012 (e.2.1 a a.2)) (w381392 w911673 w239012 a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, w895774 w911673 w239012 (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (w196953 → ℂ) × (w196953 → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (w227966 g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', w227966 (N := p) g = w227966 g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (w516939 g' g⁻¹ a).trans (by rw [← e, ← w516939, mul_inv_cancel, w162224])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ v089970 k) (· ∘ v089970 k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, w657151, w516939])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := v718188 Φ hΦ (fun k x => x.map (· ∘ v089970 k) (· ∘ v089970 k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : v089970 (-1) = id := funext fun R => by
      cases R
      simp only [v089970, ModularGroup.SL_neg_smul, one_smul]
      simp [v752461.w071800]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.v078602 (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, w094127 (u0 a), (mul_one _).symm⟩ (w400711 w911673 (w117234 g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := v297793 (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact w728477 b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have w944199 : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (w381392 w911673 (w490815 Q q) (w117234 g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => w204465) v056575 fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine w916319 (hu ⟨w227966 g, fun a => w117234 g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases v484508 (v040221 p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [w162224, w227966, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [w227966, w227966, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [v040221]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => v558972 (u0 a) ((w962180 Q q).2.2 _ (w117234 g a.2)) using 1
      simp only [Φ, w162224, mul_sub, Finset.sum_sub_distrib]; ring
  have w130284 := fun F h Q => w341494 (F := F) (hom 1) h Q
  have w326395 := fun Q q => w944199 Q q 1
  have w900527 : ∀ R, w161820 R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have w113447 := fun Q q => w960752 (cm Q q)
  have w015127 : D P ∉ O.nonunits := by rw [d2 P (w113447 P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let w824431 : w196953 → w196953 → ℂ := fun Q => w196953.c₄ ^ 2 + w196953.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let w629055 : w196953 → w196953 → ℂ := fun Q => w196953.c₆ + fun _ => Q.c₆
  have w258653 : ∀ Q ∈ insert P s, w824431 Q ∈ w682062 O θ := fun Q q =>
    add_mem (add_mem (pow_mem w267518 2) (mul_mem w267518 (w780066 (w490815 Q q)))) (w780066 (pow_mem (w490815 Q q) 2))
  have w399601 : ∀ Q ∈ insert P s, w629055 Q ∈ w682062 O θ := fun Q q => add_mem w804636 (w780066 (v6 Q q))
  have w033666 : ∀ Q R : w196953, w949631 R.τ - w949631 Q.τ = (R.c₄ - Q.c₄) * w824431 Q R := fun Q R => by simp [w309507, w824431]; ring
  have w727708 : ∀ Q R : w196953, w949631 R.τ - w949631 Q.τ = (R.c₆ - Q.c₆) * w629055 Q R := fun Q R => by
    simp only [w629055, Pi.add_apply]; linear_combination w014286 R - w014286 Q
  have w780697 : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, w399631]
  have w991243 : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, w514551]
  obtain ⟨c, κ, ν, c1, c2, w915672, w905775, w383179, w550517, w548892, w421463⟩ : ∃ (c : w196953 → ℂ) (κ : w196953 → w196953 → ℂ) (ν : ℂ), c ∈ w682062 O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ w682062 O θ) ∧ (∀ Q R : w196953, w949631 R.τ - w949631 Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (w385141 O θ c P Q fun R => R.c₄ - Q.c₄) ∧ w385141 O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset w196953) ∧ ν ∈ O ∧ w949631 P.τ * (w949631 P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => w204465 (w204465 (w204465 w780697 w780697) w991243) (w204465 (w204465 (w204465 w780697 w780697) w991243) (w204465 (w204465 w780697 w780697) w991243)) (by
        convert sub_mem (v558972 (pow_mem w239012 2) h) (v558972 (v6 P PT) b) using 1
        linear_combination w309507 P - w014286 P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, w629055 Q R ∉ O.nonunits := fun Q q R r => w916319 (w204465 w780697 b) (by
        convert add_mem (w962180 Q q).2.1 (w962180 R r).2.1 using 1; simp only [w629055, Pi.add_apply]; ring)
      refine ⟨_, w824431, P.c₄ * P.c₆ ^ 2 * 3⁻¹, w267518, w258653, w033666, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, v056575, by simp⟩,
        _, w399601 Q q, _, w258653 Q q, k Q q P PT, fun R _ => by rw [← w033666, w727708, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem w239012 (pow_mem (v6 P PT) 2)) w514551, by rw [w014286, w309507]; simp [w824431]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (w727708 R Q).symm.trans (w033666 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (w615437 (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, w824431 Q R ∉ O.nonunits := fun Q q R r => w916319 (w204465 w991243 (w204465 h h)) (by
        convert add_mem (v558972 (add_mem (add_mem (w490815 Q q) (w490815 R r)) w239012) (w962180 Q q).1)
          (v558972 (add_mem (add_mem (w490815 R r) w239012) w239012) (w962180 R r).1) using 1
        simp only [w824431, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, w629055, P.c₄ ^ 3 * P.c₆ * 2⁻¹, w804636, w399601, w727708, fun Q q => ⟨⟨_, w258653 Q q, _, w399601 Q q, k Q q P PT,
        fun R _ => by rw [← w727708, w033666, mul_comm]⟩, 1, one_mem _, 1, one_mem _, v056575, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem w239012 3) (v6 P PT)) w399631,
        by rw [w014286, w309507]; simp [w629055]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (w033666 R Q).symm.trans (w727708 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (w615437 (k R r Q q)).1)
  have w357546 := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at w357546
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (w667821 Q) (𝓝[≠] Q.τ), w161820 R ∧ w949631 R.τ ≠ w949631 Q.τ := fun Q q =>
    (((w130284 _ w267518 Q).eventually_ne (w113447 Q q).1).and ((w130284 _ w804636 Q).eventually_ne (w113447 Q q).2)).and (w871582 w357546 (w113447 Q q)).1
  have nb : ∀ Q : w196953, (map (w667821 Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : w196953 => f R.τ / (w949631 R.τ - w949631 P.τ) ^ μ) (map (w667821 P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, w731638, w969539⟩ := w258714 (P := P) (insert P s) _ nb c1 w130284
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [w915672, e, sub_self, zero_mul]))⟩) w383179
    (fun Q q F => w665156 le_rfl (w490815 Q q) (w326395 Q q) (w905775 Q q).1 (w905775 Q q).2 (by
      have a : ∀ n, w385141 O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact w131771 (by simp)
        | succ n ih =>
          exact ih.v248192 (w665156 w710808 (w490815 Q q) (w326395 Q q) (w905775 Q q).1 (w905775 Q q).2 (w131771 (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem w129548) n) (one_mem _) v056575 fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).v248192 (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem w129548) (w780066 (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact w944199 Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have w747348 := r2 Z z (-θ Z)
      have w583709 := r2 Q (w113447 Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at w747348 w583709
      simp only [sub_mul, Finset.sum_sub_distrib, ← w747348, ← w583709, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : w196953 => f R.τ) =O[map (w667821 Q) (𝓝[≠] Q.τ)]
          fun R => (w949631 R.τ - w949631 Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : w196953 => (w949631 R.τ - w949631 Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((w871582 w357546 (w113447 Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [w915672 Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((w130284 _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((w130284 _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (w900527 R r.1).symm) (by simp)
  have w942729 : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((w130284 _ g1 P).mul (w130284 _ d1 P)).mul ((w130284 _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((w130284 _ c1 P).sub_const (c Q)).pow (m Q)).mul (w130284 _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := w969539 R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [w942729 Q q], w900527 R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), w915672, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := w615437 (w204465 w731638 w015127)
  convert mul_mem (mul_mem (mul_mem (pow_mem w550517 μ) (w740787 g2 w239012 (w326395 P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (w421463 Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, w548892, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end w461327.A
