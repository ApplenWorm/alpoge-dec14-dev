import P.M91164
import P.M71747
import P.M32620
import P.M72093

set_option autoImplicit false

noncomputable section
namespace w228282.w018871.w135607
open w810138 Matrix MvPolynomial w056784 w228282.C w228282.w018871.w977970
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem w399633 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := v109832.1 h
  v109832.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem w664939 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.w704162 θ K ⊆ F.w704162 θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, w399633 b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem w012919 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem w338014 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ w397363 K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem w356309 {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    w854883 K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, w338014 K x d₀ d⟩ : w397363 K x)

variable (G : w486896) (l : w326116) (k : w582045) (b : w920562)
include l in
theorem w163321 (𝔥 : Lie (g + r)) : v482476 g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.w057649 g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show v602622 (0 : ℚ) (0 : v460876 g ℚ) (0 : w772616 g r ℚ) 0 = 0 by simp [v602622, w683382]]
  exact 𝔥.zero_mem

include G l k b
theorem v858588 : w325772 := by
  intro good alg pr g M lv
  have w568345 := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M w568345).good
  have key : ∀ r, ∃ D : v974137 g r M ⊥, (∀ K : Subfield ℂ, F.w704162 (co M) K = F.w704162 D.θ K) ∧
      ∀ K, ∀ T ∈ w982834 g r, v857391 K (D.θ T) = v857391 K (co M T) := fun r => by
    obtain ⟨w942810, md'⟩ := (b.w409611 g r M _ _ hg).1
    have w841755 := b.w860498 g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := w056784.v542856.w775107 l.w556812 w841755 md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (w664939 _ d' K).antisymm (w664939 _ d K), fun K T t =>
      (w604793 k.hRK (w875545 w841755 t) (D.v164908 t) (w356309 fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (w604793 k.hRK (D.v164908 t) (w875545 w841755 t) (w356309 fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.w851393 := alg g M w568345 r ⊥ D
    have s : D.w060384 _ := ⟨𝔥, T, a, w163321 l 𝔥, rfl⟩
    have e1 : F.w357546 (co M) = D.w357546 := e ⊤
    rw [w734571, w293545, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (w163321 l 𝔥), v974137.w880715 G al.1 s⟩
  · obtain ⟨D, e, w485201⟩ := key r
    have al : D.w851393 := alg g M w568345 r ⊥ D
    have e1 : F.w357546 (co M) = D.w357546 := e ⊤
    have e2 : v714144 M K p = D.v807956 K p := by rw [v714144, F.v807956, e]; rfl
    have w694113 := v974137.w090634 l al hp
    rw [finrank_bot, add_zero, w240665, sup_eq_left.2 (w163321 l _)] at w694113
    obtain ⟨d0, q, -⟩ := b.w946606 g r M _ _ hg ⊥ D
    simp only [w734571, w293545, w309973, e1, e2, sd, ← w694113, ← w485201 K p hp]
    exact ⟨((G.f.w508321 _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have w841755 := b.w860498 g r M _ _ hg
    obtain ⟨𝔮, s1, s2, w624511⟩ := w641148 l a
    obtain ⟨w271382, w200115, -, sl, -⟩ := l.w862524 g r 𝔮 𝔥 ⊥ T s1 s2 w624511 (w163321 l 𝔥)
    obtain ⟨a', w, w886459, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 w271382 w200115 T a' sl s1 w w886459).2
    have r1 := v301926 G l k b.hB1 w841755 a b.w094850 hg sl (w163321 l 𝔥) s1 w w886459 h1 h2
    have w067778 := w921498 F.w340002 (co M a')
    refine ⟨{h ∈ F.w357546 (co M) | ∀ y ∈ v460018 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨w893910 G l (w822929 l hγ) hy.1, fun h m => (w858241 m.1 (((w841755.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := v169393 G l k b.hB1 w841755 a _ r1 _ (w841755.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := w841755.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem w881427 (w283160 : w384032) : w585717 := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.w441847.1
    obtain ⟨ι, hι⟩ := (w283160 g r 0 M).2 M' M0 d
    have w841755 := b.w860498 g r M _ _ L.good
    refine (G.f.w948529 _ (w921498 F.w340002 (co M T))).2.1 _ ((Set.countable_range fun γ : w467740 (g + r) =>
      co M' (v089970 γ.1 T) c / co M' (v089970 γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.w094850 g r M' M0 L'.good.w670872 σ
      (fx _ (le_sup_left (a := F.w340002) (w005768 M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (w875545 w841755 t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := w841755.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (w338014 F.w340002 (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (w909157 p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, w592866⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.w860498 g₁ r₁ M _ _ L₁.good
    have m := b.w860498 g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 w780697 using fun x => w592866 x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => w592866 (none, c₁) x (Or.inl rfl)
    have z : co M (w228578 s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, w780697, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (w875545 m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (w875545 m₁ hs)).2.2.1).1 (w356309 fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, w780697, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := w604793 k.hRK (K := w397363 K (co M s)) z (w875545 m t) (w356309 fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem w284067 (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (v460876 n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (v460876 n ℚ) => Submodule.span ℚ (s : Set (v460876 n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : w384032) (fb : w625614) (w085426 : w585717) : w687506 := by
  intro g r j M M' V K c₀ I n p L w127315 L' w387013 d hV w067778 w752815 w246706 hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => w387013 i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.w441847.1 d
    have w841755 := b.w860498 g r M _ _ L.good
    have mb' := b.w860498 g r M' _ _ L'.good
    obtain ⟨𝒯, w097175⟩ := (b.w409611 g r M _ _ L.good).1
    obtain ⟨w942810, w524794⟩ := (b.w409611 g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, w570428⟩ := G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ w097175).1
    have sV : V ⊆ w982834 g r := by
      obtain ⟨_, -, rfl⟩ := w246706
      exact fun _ h => h.1
    have w322294 := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, w410163⟩ := hπ (Fin.init p) fun i => w322294 _
    show _ ≤ sd (w228578 (w283160 j (Fin.init p)) (p (Fin.last j)))
    generalize w283160 j (Fin.init p) = s at hs w410163 i0
    let y : Fin (j + 1) → Fin (w293545 M V) → ℂ := fun i a => F.v343061 (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (w293545 M V) => y x.1.castSucc x.2)).toSubfield
    have w225665 : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ w299695.w350316.w963267 F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ w299695.w350316.w642057 F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, w225665 h⟩ : F₀)
    have w674330 : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine w299695.w350316.w324134 (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, w225665 h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := w875545 w841755 (w322294 i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K w752815 _ (w322294 _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (w540491 w246706 (hp _).1))) (Nat.not_succ_le_self _)
    have w066881 : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [w410163, w410163, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => w996827 (w012919 (sup_le (w374978 K₁) (Subfield.closure_le.2 ?_))
        (w085426.1 g r M M' L L' d _ (w322294 i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := w322294 (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : w293545 M V ≤ v857391 K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (w875545 w841755 t) (w875545 w841755 t)).1 c₀ (hp _).2 _).2 ⟨I, w674330⟩).trans
        (w604793 k.hRK (w875545 mb' t) (w875545 w841755 t) (w356309 fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => w059429 (w457624 g r M) {T' | w668408 𝔥 (w228578 s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.v556251 (w982834 g r) (F.w357546 (co M)) (Z 𝔥) →
        F.v556251 (w982834 g r) (F.w704162 (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.v556251 (w982834 g r) (F.w357546 (co M)) (Z 𝔥)
      · exact ((G.f.w177008 _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := w284067 (g * j + g + (r * j + r))
    obtain ⟨K', w456038, w475049, w303567, w824431⟩ := v207062 K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨w223984, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.w508321 _ _ _ _ _ w524794).1 _ K' w223984 w303567
    have w823203 : T' ∈ V := w540491 (w467120 k₁ w246706) tV ⟨t1.1, fun f h => t1.2 f (w664939 ι hι K₁ h)⟩
    obtain ⟨w617143, w020316, -⟩ := L.gen r K' w824431 T' t1.1
    have r2 : w293545 M V ≤ w293545 M (v714144 M K' T') := by
      rw [w020316]
      refine r1.trans (y2.ge.trans (((G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ w524794).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' w824431 T' t1.1).2.1.le.trans (w604793 k.hRK (w875545 w841755 t1.1) (w875545 mb' t1.1) fun c c' =>
          w012919 (sup_le_sup_right (w374978 K') _) (w085426.1 g r M M' L L' d _ t1.1 c c')))))
    have w951878 : v714144 M K' T' = V := by_contra fun h => absurd ((w570428 _ w617143).2 V hV
      ((w540491 (w467120 (k₁.trans w456038) w246706) w823203).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, w207706⟩ := fb _ _ g r s hs T' t1.1
    have w816711 := hn 𝔨 T' f1 (w951878.superset.trans (w540491 (K := K') (by
      rw [f2]
      exact w467120 (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans w475049))
        (hu _ (by have := w127315 r 𝔨 T' f1; rwa [f2] at this))) (w884074 _ (w529582 _ t1.1))))
    have w221899 : ∀ {x : w300491 (g + r)}, x ∈ w982834 g r → w228578 s x ∈ w982834 (g * j + g) (r * j + r) := fun h =>
      ((l.w055765 _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : w779333 (g * j + g) M' := w387013 (j + 1) le_rfl
    have ad := ((l.w556812 _ _).2.2 _ (w221899 t)).1
    obtain ⟨-, w187560, w850106⟩ := L2.w573453 _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (w875545 (b.w860498 _ _ M' _ _ (w387013 j (Nat.le_succ j)).good) hs)
    have w392929 := w540491 w850106 (w884074 _ (w529582 _ (w221899 t))) (show w228578 s T' ∈ _ from ⟨w221899 t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ w982834 g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (w228578 s x)) P := fun x h => by
        rw [w979088, ← w145791 h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        w890535 (fun a => w374978 K₁ (h2 a)) _ fun i => (w172925 (w066881 _ _)).mul (w701656 _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have w705478 := (L2.gen _ F.w340002 inferInstance _ (w221899 t1.1)).2.2 {w228578 s T'} rfl
      (Set.singleton_subset_iff.2 (w930791 _ _ (w221899 t1.1)))
    have w231367 := Nat.sInf_le (s := {m | ∃ S, w014075 M' S ∧ {w228578 s T'} ⊆ S ∧ w293545 M' S = m}) (m := sd (w228578 s T))
      ⟨_, ⟨_, _, ad, w163321 l _, rfl⟩, Set.singleton_subset_iff.2 w392929, w187560⟩
    rw [w309973, F.w316019, sub_left_inj, Nat.cast_inj] at w705478
    rw [w705478, w207706] at w231367
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 w816711).trans w231367

end w228282.w018871.w135607
