import P.M00159
import P.M58304
import P.M63070

set_option autoImplicit false
noncomputable section
namespace w399838.B.w422978
open Matrix Complex MvPolynomial Filter Topology w810138
open w299695 (w476770 w844193 w929030 w337895 Le)
open w810138.N (w794850)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w282571 {ι : Type} [Fintype ι] (U : Submodule ℂ (ι → ℂ)) : ∃ a : Matrix ι ι ℂ, ∀ x, a *ᵥ x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (LinearMap.id - U.subtype ∘ₗ π), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.symm.subst (motive := (· ∈ U)) (π x).2, fun h => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, h⟩)).symm⟩
theorem v500975 {α β : Type} {s : Finset α} (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {n : ℕ}
    (k : ∀ Q ⊆ s, (∀ x ∈ Q, ∀ x' ∈ Q, f x = f x') → Q.card ≤ n) : s.card ≤ n * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h n fun y _ => k _ (Finset.filter_subset _ _)
    fun x m x' m' => (Finset.mem_filter.1 m).2.trans (Finset.mem_filter.1 m').2.symm
variable (w055909 : w844193) (w364621 : w510821.w549130)
include w055909 w364621
theorem v939934 {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] {c D : ℕ} {K : w920401.w263970 c} {L : List (w920401.w523590 κ)} (ok : K.ok (2 * D) L)
    {H : ν → w929030 κ} (h : ∀ a, w476770 L D (H a)) (z : {x | ∀ a, H a x = 0}.Countable) (P : Finset (κ → ℝ))
    (hP : ∀ x ∈ P, ∀ a, H a x = 0) : P.card ≤ w920401.w731930 (c + 11) (2 * D) := by
  have w := fun a => ((w055909 κ L D 0 _ 0).2.2.1 (h a)).2.2.2
  have cl : IsClosed {x | ∀ a, H a x = 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_eq (((w a).2.2 _ (K.out ok).2.2.1).1 0).continuous continuous_const
  have e : ∀ x, (∑ a, fun x => ‖H a x‖ ^ 2) x = 0 ↔ x ∈ {x | ∀ a, H a x = 0} := fun x => by
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp
  replace hP : ↑P ⊆ {x | ∀ a, H a x = 0} := hP
  generalize {x | ∀ a, H a x = 0} = Z at *
  have k : ∀ Q : Finset (κ → ℝ), ↑Q ⊆ {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p} → Q.card ≤ w920401.w731930 (c + 11) (2 * D) := fun Q hQ => by
    have := w364621 c K κ (2 * D) L (∑ a, fun x => ‖H a x‖ ^ 2) ∅ 1 Q ⟨ok, sum_mem fun a _ => (w a).1, le_rfl,
      fun p => ⟨C ((∑ a, fun x => ‖H a x‖ ^ 2) p), (totalDegree_C _).trans_le (Nat.zero_le _), fun x => by
        rw [Finset.piecewise_empty, eval_C]⟩, fun p m => ⟨(e p).2 (hQ m).1, fun _ u => absurd u (Finset.notMem_empty _), fun p' _ =>
          ⟨fun _ _ => by
            rw [Finset.piecewise_empty]
            exact (hQ m).2.mono fun x u v _ i _ => congrFun (u ((e x).1 v)) i, fun u => funext fun i => u i (Finset.notMem_empty i)⟩⟩⟩
    rwa [Real.one_rpow, mul_one, Finset.card_empty, zero_add, Nat.cast_le] at this
  have f : {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p}.Finite := by_contra fun n =>
    let ⟨Q, u, v⟩ := Set.Infinite.exists_subset_card_eq n (w920401.w731930 (c + 11) (2 * D) + 1)
    Nat.not_succ_le_self _ (v.ge.trans (k Q u))
  have := cl.completeSpace_coe
  have := z.to_subtype
  refine k P fun p m => closure_minimal ?_ (f.isClosed.preimage continuous_subtype_val) (dense_iUnion_interior_of_closed
    (fun q : Z => isClosed_singleton (x := q)) (Set.iUnion_of_singleton Z) ⟨p, hP m⟩)
  refine Set.iUnion_subset fun q y u => ?_
  obtain rfl : y = q := interior_subset (s := {q}) u
  rw [mem_interior_iff_mem_nhds, nhds_subtype] at u
  exact ⟨y.2, ((eventually_comap (p := (· = y))).1 u).mono fun x u m => congrArg Subtype.val (u ⟨x, m⟩ rfl)⟩

theorem w667821 (l1 : v804937) {g M b₁ b : ℕ} (t : w337895 g M b₁) (hb : b₁ ≤ b) (hg : g ≤ b) (v : w662671 g ℝ) (N : ℝ) (U : Submodule ℂ (w529675 g M → ℂ))
    (z : {σ ∈ w499241 g | v987712 v (w040329 σ) = N • w040329 σ ∧ w814753 M σ ∈ U}.Countable) (P : Finset (w300491 g))
    (hP : ∀ σ ∈ P, w794850 σ ∧ v987712 v (w040329 σ) = N • w040329 σ ∧ w814753 M σ ∈ U) : P.card ≤ w299695.w731930 25 (2 * (1 + b + 2 * (b * b))) := by
  classical
  obtain ⟨J, _, _, L, K, τ, s, c1, c2, -, w905775, w383179, w550517, w548892, w421463⟩ := t
  obtain ⟨a, ha⟩ := w282571 U
  have al := w920401.A.w356135.1
  have ok := c2 (J ⊕ w613553 g × w613553 g) .inl (2 * (1 + b + 2 * (b * b))) (by omega) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hg hg])
  have pl : ∀ f, w476770 L b₁ f → w476770 (L.map (w920401.pull (Function.Embedding.inl (β := w613553 g × w613553 g)))) b₁ fun x => f (x ∘ .inl) := fun f u =>
    ⟨(al J L 0 b₁).2.2.1 _ _ _ u.1, (al J L 0 b₁).2.2.1 _ _ _ u.2⟩
  generalize L.map (w920401.pull (Function.Embedding.inl (β := w613553 g × w613553 g))) = L' at ok pl
  obtain ⟨D, hD, d1⟩ : ∃ D, 1 + b + 2 * (b * b) = D ∧ 1 + b₁ ≤ D := ⟨_, rfl, by omega⟩
  rw [hD] at ok ⊢
  have co : ∀ q, w476770 L' 1 fun x => (x (.inr q) : ℂ) := fun q => by
    simpa only [eval_X] using (w055909 _ L' 1 0 0 0).2.1 _ ((al _ L' 0 1).2.2.2.2.1 (X (.inr q)) (totalDegree_X _).le)
  have cs := fun D z => (w055909 _ L' D 0 0 0).1 z
  have mu : ∀ {n n' f f'}, w476770 L' n f → w476770 L' n' f' → n + n' ≤ D → w476770 L' D fun x => f x * f' x := fun {n n' f f'} u w le =>
    ((w055909 _ L' (n + n') D _ 0).2.2.1 (((w055909 _ L' n n' f f').2.2.1 u).2.2.1 w)).1 le
  have ad : ∀ {f f'}, w476770 L' D f → w476770 L' D f' → w476770 L' D fun x => f x + f' x := fun {f f'} u => ((w055909 _ L' D 0 f f').2.2.1 u).2.1
  have w592866 : ∀ {ι : Type} [Fintype ι] {f : ι → w929030 _}, (∀ i, w476770 L' D (f i)) → w476770 L' D fun x => ∑ i, f i x := fun {ι _ f} u => by
    have := Finset.sum_induction (s := Finset.univ) f (w476770 L' D) (fun _ _ => ad) (cs D 0) fun i _ => u i
    rwa [Finset.sum_fn] at this
  have om : ∀ p j, w476770 L' b₁ fun x => fromRows (τ (x ∘ .inl)) (1 : w300491 g) p j := Sum.rec (fun i j => pl _ (w548892 i j)) fun i j => cs _ ((1 : w300491 g) i j)
  obtain ⟨H, h1, h2⟩ : ∃ H : (w613553 g × Fin g) ⊕ (w613553 g × w613553 g) ⊕ w529675 g M → w929030 (J ⊕ w613553 g × w613553 g), (∀ k, w476770 L' D (H k)) ∧ ∀ x,
      (∀ k, H k x = 0) ↔ (of fun i j => x (.inr (i, j))) = w040329 (τ (x ∘ .inl)) ∧ v987712 v (of fun i j => x (.inr (i, j))) =
        N • (of fun i j => x (.inr (i, j))) ∧ w814753 M (τ (x ∘ .inl)) ∈ U := by
    refine ⟨Sum.elim (fun p x => ∑ q, (x (.inr (p.1, q)) : ℂ) * fromRows (τ (x ∘ .inl)) (1 : w300491 g) q p.2 +
        -I * fromRows (τ (x ∘ .inl)) (1 : w300491 g) p.1 p.2) (Sum.elim (fun k x => ∑ q, (v k q : ℂ) * x (.inr q) + -(N : ℂ) * x (.inr k))
      fun k x => ∑ i, a k i * (s (x ∘ .inl) * w814753 M (τ (x ∘ .inl)) i)), ?_, fun x => ?_⟩
    · rintro (p | k | k)
      exacts [ad (w592866 fun q => mu (co _) (om _ _) d1) (mu (cs 1 _) (om _ _) d1),
        ad (w592866 fun q => mu (cs b₁ _) (co _) (by omega)) (mu (cs b₁ _) (co _) (by omega)), w592866 fun i => mu (cs 1 _) (pl _ (w421463 i)) d1]
    rw [Sum.forall, Sum.forall, ← ((l1 g).1 _ (w383179 _).1).2.2.2.2, ← U.smul_mem_iff (w383179 (x ∘ .inl)).2, ← ha, w408147, ← Matrix.ext_iff,
      ← Matrix.ext_iff, funext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (and_congr (forall₂_congr fun i j => ?_) Iff.rfl)
    · rw [Sum.elim_inl, neg_mul, add_neg_eq_zero]
      rfl
    · rw [Sum.elim_inr, Sum.elim_inl, neg_mul, add_neg_eq_zero, ← ofReal_inj]
      simp only [v987712, of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul]
  choose! tt ht using fun p hp => w550517 p (hP p hp).1
  have := v939934 w055909 w364621 ok h1 (Set.MapsTo.countable_of_injOn (f := fun x => τ (x ∘ .inl))
    (t := {σ ∈ w499241 g | v987712 v (w040329 σ) = N • w040329 σ ∧ w814753 M σ ∈ U})
    (fun x u => let ⟨p, q, r⟩ := (h2 x).1 u; ⟨(w383179 _).1, by rwa [← p], r⟩) (fun x u y w e => funext (Sum.rec (congrFun (w905775 e))
      fun q => congrFun₂ (((h2 x).1 u).1.trans ((congrArg w040329 e).trans ((h2 y).1 w).1.symm)) q.1 q.2)) z)
    (P.image fun σ => Sum.elim (tt σ) fun q => w040329 σ q.1 q.2) (Finset.forall_mem_image.2 fun σ m => (h2 _).2 (by
      rw [Sum.elim_comp_inl, ht σ m]
      exact ⟨rfl, (hP σ m).2⟩))
  rwa [Finset.card_image_of_injOn fun p m q m' e => (ht p m).symm.trans ((congrArg τ (funext fun i => congrFun e (.inl i))).trans
    (ht q m')), ← w299695.w284523] at this
omit w055909 w364621

theorem w146885 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w924829 : w311857) (w599009 : w997614) : w713486 := fun w055909 w364621 g M b₀ b₁ b N 𝔥 σ G t h0 h1 w222901 ad w807418 hN U F P hF hP => by
  classical
  have w293545 : ∀ x, x ∈ v232593 𝔥 ↔ w668408 𝔥 x := fun x => ⟨fun ⟨u, _, v, w⟩ => ⟨u, ad.2.1, (((l1 g).1 x u).2.2.2.2 _).1 w ▸ v⟩,
    fun u => ⟨u.1, _, u.2.2, (((l1 g).1 x u.1).2.2.2.2 _).2 rfl⟩⟩
  have M0 : 0 < 8 * M ^ 2 := by have := G.v585129; positivity
  choose π ζ w617143 _ w020316 using G.base.mono
  replace w020316 : ∀ γ : w467740 g, ∀ x ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧ (fun i => (ζ γ i)⁻¹ * w814753 M (v089970 γ.1 x) (π γ i)) = s • w814753 M x := fun γ x m =>
    let ⟨s, u, w⟩ := w020316 γ x m
    ⟨s, fun e => pow_ne_zero _ (((w079641 g).2.1 γ).2 x m).1 (by rw [← u, e, zero_pow (by omega)]), funext fun i => by
      rw [w, mul_comm s, mul_assoc, inv_mul_cancel_left₀ fun e => zero_ne_one (α := ℂ) (by rw [← w617143 γ i, e, zero_pow M0.ne'])]
      rfl⟩
  choose! γ 𝔨 v w456038 w475049 w303567 w824431 w353047 using fun x (m : x ∈ P) => show ∃ (γ : w467740 g) (𝔨 : Lie g) (v : w662671 g ℤ), w794850 (v089970 γ.1 x) ∧
      (∀ p q, |(v p q : ℝ)| ≤ b * N ^ 2) ∧ (∀ Y, v987712 (v.map (Int.cast : ℤ → ℝ)) Y = (N : ℝ) • Y ↔ Y ∈ w398963 𝔨) ∧ w040329 (v089970 γ.1 x) ∈ w398963 𝔨 ∧
        v089970 γ.1 '' v460018 𝔥 x = v460018 𝔨 (v089970 γ.1 x) by
    have a := (w293545 x).1 (hP x m).1
    obtain ⟨γ, r⟩ := G.red.1 x a.1
    obtain ⟨u, -, w⟩ := w599009 g _ ((w079641 g).2.1 γ).1
    obtain ⟨𝔨, c⟩ := u 𝔥
    obtain ⟨-, w247127, w187560⟩ := w _ _ c
    obtain ⟨n, -, n1, w570428, -⟩ := w187560 x a.1
    rw [← funext ((w079641 g).1 γ.1)] at n n1 w570428
    replace n := n ⟨a.1, a.2.1, fun A u => ((w166225 g).2.2 𝔥).2.2.1 _ a.2.2 _ ((((w166225 g).2.2 𝔥).2.1 A).2 u)⟩
    obtain ⟨v, v1, v2⟩ := w222901 𝔨 _ N (G.red.2.1 _ r) n (w247127 γ rfl N w807418)
    obtain ⟨e1, e2, -⟩ := (w924829 g 𝔨 _ n).2.2.2.2.2 N v ⟨w807418.1, v2⟩
    exact ⟨γ, 𝔨, v, r, v1, fun Y => ⟨fun e => ((w398963 𝔨).smul_mem_iff (Nat.cast_pos.2 w807418.1).ne').1 (e ▸ e1 Y), e2 Y⟩, (n1 a).2.2, w570428⟩
  have w586492 := G.w131021.trans h0
  have a : ∀ {n j}, n ≤ b → Le j b n := Le.v570375
  have w915672 : Le 4 b (2 * (1 + b + 2 * (b * b))) :=
    Le.mul Le.v952775 ((Le.add (j := 1) Le.v952775 (a le_rfl)).add (Le.mul Le.v952775 (Le.mul (j := 0) (a le_rfl) (a le_rfl))))
  have w905775 : Le (25 + 4) b (w299695.w731930 25 (2 * (1 + b + 2 * (b * b)))) := fun B => (w299695.w566885 25 (w915672 B)).trans (w299695.w506559 25 4 b).le
  have ch := w667821 w055909 w364621 l1 t h1 w586492
  generalize w299695.w731930 25 (2 * (1 + b + 2 * (b * b))) = Δ at w905775 ch
  refine (v500975 (n := Δ) ((Fintype.piFinset fun _ => Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)) ×ˢ Finset.univ ×ˢ
      Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset)
    (fun x => (fun p : _ × _ => v x p.1 p.2, ⇑(π (γ x)), ζ (γ x))) (fun x m => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots M0).2 (w617143 _ i))⟩⟩) fun Q hQ hQ' => ?_).trans ?_
  · have := (w475049 x m p.1 p.2).trans (show (b : ℝ) * N ^ 2 ≤ b * b ^ 2 by gcongr)
    exact_mod_cast this
  · obtain rfl | ⟨x₀, m₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le _
    have q : ∀ x ∈ Q, x ∈ P ∧ v x = v x₀ ∧ ⇑(π (γ x)) = π (γ x₀) ∧ ζ (γ x) = ζ (γ x₀) := fun x m => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hQ' x m x₀ m₀)
      exact ⟨hQ m, Matrix.ext fun i j => congrFun e1 (i, j), Prod.mk.inj e2⟩
    have w209388 := fun x m => w020316 (γ x) x (hP x (q x m).1).1.1
    have p₀ := (q x₀ m₀).1
    have : Countable (v460876 g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have := ch ((v x₀).map Int.cast) N (U.comap (LinearMap.pi fun i => (ζ (γ x₀) i)⁻¹ • LinearMap.proj (π (γ x₀) i)))
      ((Set.countable_range fun p : w467740 g × F => v089970 (γ x₀).1 (v089970 p.1.1 p.2.1)).mono fun τ ⟨u1, w780697, w991243⟩ => by
        obtain ⟨x, w, rfl⟩ := (w353047 x₀ p₀).ge ⟨u1, sub_mem ((w303567 x₀ p₀ _).1 w780697) (w824431 x₀ p₀)⟩
        obtain ⟨s, s0, e⟩ := w020316 (γ x₀) x w.1
        obtain ⟨y, w223984, y2, w501625⟩ := hF x ((w293545 x).2 ⟨w.1, ad.2.1, by simpa using add_mem w.2 ((w293545 _).1 (hP _ p₀).1).2.2⟩)
          ((U.smul_mem_iff s0).1 (e.subst (motive := (· ∈ U)) w991243))
        obtain ⟨δ, -, rfl⟩ := G.base.sep y y2.1 x w.1 w501625
        exact ⟨(δ, ⟨y, w223984⟩), rfl⟩) (Q.image fun x => v089970 (γ x).1 x) (Finset.forall_mem_image.2 fun x m => by
        obtain ⟨u, e1, e2, w694113⟩ := q x m
        obtain ⟨s, -, e⟩ := w209388 x m
        rw [← e1, ← e2, ← w694113]
        exact ⟨w456038 x u, (w303567 x u _).2 (w824431 x u), e.symm.subst (motive := (· ∈ U)) (U.smul_mem s (hP x u).2.1)⟩)
    rwa [Finset.card_image_of_injOn fun x m x' m' e => (hP x (q x m).1).2.2 x' (q x' m').1 (by
      obtain ⟨⟨s, s0, u⟩, s', s1, u'⟩ := And.intro (w209388 x m) (w209388 x' m')
      rw [(q x m).2.2.1, (q x m).2.2.2, show v089970 (γ x).1 x = _ from e] at u
      rw [(q x' m').2.2.1, (q x' m').2.2.2, u] at u'
      exact ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul, u', inv_smul_smul₀ s1]⟩)] at this
  have c0 : Fintype.card (w529675 g M) ≤ b := by simpa [two_mul] using G.le.2.trans h0
  have c1 : Le 1 b (Fintype.card (w613553 g)) := ((a w586492).add (a w586492)).v558824 (by simp)
  have c2 : Le 3 b (b * b ^ 2) := (a le_rfl).mul (Le.pow (j := 0) (a le_rfl) Le.v952775)
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    show (Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)).card = b * b ^ 2 + b * b ^ 2 + 1 by rw [Int.card_Icc]; omega]
  refine w299695.up (w299695.w938564 (G.w641148.mono h0) (Le.mono (j := 25 + 4 + 1) (Le.mul w905775
    (Le.mono (j := 8) (Le.mul (((c2.add c2).add Le.v952775).pow ((c1.mul c1).mul (c1.mul c1)).mono) (Le.mul ((a c0).pow (a c0))
      (Le.pow (j := 4) ?_ (a c0))))))))
  exact (Le.mul Le.v952775 (Le.pow (j := 1) (a (G.le.1.trans h0)) Le.v952775)).v558824
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

end w399838.B.w422978
