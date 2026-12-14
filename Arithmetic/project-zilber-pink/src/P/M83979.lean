import P.M75109
import P.M18807
import P.M13361
import P.M38710

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w581521.L w175273.L w892357 w810138.F Module Matrix Metric Filter Topology
open w810138 (w478944)
open w228282 (w143928.mono w143928.v873474)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}

theorem w251867 (a : w481439) (w318025 : w262357) (w419095 : w228282.w642562.w886607 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ v460018 (w228282.v482476 g 𝔲, ⊥) x ↔ z.1 ∈ w228282.v460018 (w228282.v482476 g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.w556812 g r).2.2 _ h.1).2.2.2.2.2 𝔲 w419095).2.1
  have w277002 : v504839 B (w228282.v482476 g 𝔲) ≤ ⊥ := fun c hc => B.w979631.1 (((LieSubalgebra.mem_bot _).1
    (w677354 a (w868578 ((w117698 a nu.2.1).1.trans w369974.le) hc))).trans (map_zero _).symm)
  have w694113 := sub_eq_zero.1 (w058938.le (w156905.2 w277002 ((w015639 (B := B) a w318025 nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (w682564 i).symm.trans ((congrFun (sub_eq_zero.1 (w058938.le u.2)) _).trans (w682564 i))
  · rw [show B.v687841 z = B.v687841 x from congrArg₂ (w234091.v780494 B.e) w694113 e]; exact ⟨w105584 h, by simp⟩
theorem w163321 (a : w481439) (𝔩 : w810138.Lie (g + r)) : w228282.v482476 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem w084031 (a : w481439) (w318025 : w262357) (w914363 : w918180) (al : w809032) : w294480 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, w496948 l x →
    w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) ∧ dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) = w457948 l x := fun g =>
  w143928.mono (w143928.v873474 (w143928.v873474 (w914363 g) (al g)) (a.b.w866508 g)) fun M _ ⟨⟨w914363, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : v556251 (B.X r) (w357546 (w228768 𝒟.θ θ)) = v556251 (B.X r) (w357546 (w228768 (w228282.co M) θ)) := funext fun W => propext
      ((((w914363 r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := w228282.N.w368519 c u
        obtain ⟨v1, v2⟩ := (w251867 a w318025 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.w556812 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [w228282.w821985] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [w228282.v394629]) v2]))
    have e1 : w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) = w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) := by unfold w810138.F.w989219; rw [e]
    have e2 : dim (B.X r) (w357546 (w228768 𝒟.θ θ)) = dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) := by unfold w810138.F.dim w810138.F.v043199; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (w163321 a _)
open MvPolynomial in
theorem w455979 (G : w228282.w486896) (k : w228282.w582045) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : v827334 X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, w989219 X (w357546 θ) (v807956 X θ K p) ∧
      dim X (w357546 θ) (v807956 X θ K p) = w228282.v857391 K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (w255389 θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, w042049⟩ := G.f.w075710 κ K (v343061 θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (v343061 θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [w228282.w949402, w228282.w145791 h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : v246913 X θ (w071643 K (v343061 θ c p)) = v807956 X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.w344779 p hp
  obtain ⟨w087246, w105579⟩ := (((G.f.w227671 _ _ X θ 𝒯 m).2 c).2 (w071643 K (v343061 θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (v343061 θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show w071643 K (v343061 θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, v343061] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at w087246 w105579
  refine ⟨w087246, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.w602140 _ _ X θ 𝒯 m).2 _ c w087246 ⟨p, w228282.w930791 _ _ hp, hc⟩, w105579, (G.f.w294458 _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => w042049 j i

theorem w252031 (a : w481439) (x₀ : w037870) (w318025 : w262357) (w079641 : w968803) (w097175 : w282578) : w807955 := by
  classical
  intro w749342 l1 w166225 w914363 al w579066 ge g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (w143928.v873474 (w914363 g) (al g)) (w143928.v873474 (w579066 g) (ge g))) (w143928.v873474 (w097175 g) (w084031 a w318025 w914363 al g))) ?_
  rintro M M0 ⟨⟨⟨w914363, al⟩, w579066, ge⟩, w097175, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨w763775, m₀⟩, w914363, -⟩ := w914363 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨w085098, m₁⟩, sep⟩ := w097175 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.w602140 _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.w602140 _ _ _ _ _ m₁).1
  obtain ⟨-, cp, w411366, w341327, -⟩ := a.G.f.w398042 _ _ _ n₀
  obtain ⟨int, -, -, w735226, st⟩ := a.G.f.w398042 _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := w455979 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := w455979 a.G a.k m₁
  have fd : ∀ Y, v556251 (B.X r) (w357546 (w228768 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ v556251 (B.X r) (w704162 (w228768 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.w177008 _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, w475049, w303567, -, -, w629055⟩ := w228282.w881357 (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at w629055
    exact ⟨K, Set.countable_coe_iff.1 w303567, w228282.w467120 (Subfield.closure_le.2 w629055.1) c, w475049, w629055.2⟩
  have du : ∀ W Y, w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) W → v556251 (B.X r) (w357546 (w228768 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) W ≤ dim (B.X r) (w357546 (w228768 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, w456038, w475049, w303567, w824431, w353047⟩ := fd Y y
    obtain ⟨q, w087246, w105579⟩ := (a.G.f.w508321 _ _ _ _ _ m₀).1 W K w w456038
    have hq := (w105579 w087246).1
    refine ⟨_, (g₁ K w303567 w353047 q hq).1, w105579.trans (w228282.w540491 (((w914363 K).1 _).1 (w228282.w434812 _ _ _ q)).1 (w228282.w930791 _ _ hq)), w228282.w540491 w475049 (s w087246), ?_⟩
    rw [(g₁ K w303567 w353047 q hq).2]
    exact ((w341327 _ _ w105579).trans (g₀ K w303567 w824431 q hq).2.le).trans ((w914363 K).2 q hq).2.1
  have eq₁ : ∀ W W', w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) W → w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (w357546 (w228768 𝒟.θ θ)) W' ≤ dim (B.X r) (w357546 (w228768 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((w914363 ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 w780697 using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (w579066 r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := w523262 a.G.f.w398042 n₁ z₀
  obtain ⟨⟨l₀, y₀, w617143, w020316, rfl⟩, w209388⟩ := z₀.1
  obtain ⟨K, w456038, w475049, w303567, w824431, w353047⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.w508321 _ _ _ _ _ m₁).1 W K w.1 w456038
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', w802905, w538570⟩ := (a.G.f.w508321 _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 w456038
  have hp' := (w538570 w802905).1
  have par := (sep p hp p' hp').2 w802905
  have w179563 : v460018 (w228282.v482476 g 𝔲, ⊥) p' ⊆ v807956 (B.X r) (w228768 (w228282.co M) θ) K p' := fun z u => w538570 (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', w906271, e'⟩ := (sep p' hp' z hz).2 (w884074 u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero w906271 s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K w303567 w824431 p' hp'
  have e₁ := ((w914363 K).2 p' hp').2.2 w179563
  have e₂ := (w735226 _ _ (p2.trans (w228282.w706215 K par).ge)).trans (g₁ K w303567 w353047 p' hp').2.le
  have w990987 := w228282.w540491 (((w914363 K).1 W).1 w475049).1 (w228282.N.w418514 w475049 p1 hp' par)
  obtain ⟨Y, w223984, y2⟩ := (w411366 _ c1 fun Y y => y.1.1.1).2 _ s₀ ((w990987.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := w920557 a.G.f.w398042 n₀ (w930344 M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := w780697 Y w223984.1.1 W₁ v2
  have d₁ := w523262 a.G.f.w398042 n₀ le
  have d₂ := w156225 (X := B.X r) (𝓕 := w357546 (w228768 (w228282.co M) θ)) (w060384 := w930344 M ⊥) ⟨l₀, y₀, w617143, w163321 a _, rfl⟩ (w990987.trans w209388)
  have ul : w228282.v482476 g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, w207706, w816711, w337210, w182488, -⟩, -⟩ := w079641 g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := w166225 g r B _ Ω Φ ((fun q : w810138.w467740 (g + r) × w473129 B.D.n => v481252 q.1 q.2 '' v460018 l x) ''
      {q | w228282.w419489 q.1 ∧ q.2 ∈ B.D.w499190 3}) f1 (f2.isConnected ⟨0, w207706⟩) w182488 (w337210.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (w749342 g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, w207706, (f1.eventually_mem w207706).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (w179563 (w337210.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨w228282.w822929 a.l i, w912113 x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (w749342 g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (w337210.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨w630743, w367541, -⟩ := (a.l.w077218 g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (w856841 a (nu p' hp').1 w630743).1 fun T u => w367541.ge (h' (a := (T, p'.2)) ((w251867 a w318025 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (w228282.w120770 a.G a.l (w228282.w208700 a.l i) (w228282.w066414 γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.w057649 g r).2.2.1 𝔲 A).1 hA
    exact (a.l.w077218 g r _ _ w630743).2.2.2.2 S (ev (w228282.N.w164644 a.l 𝒟.symm hp'.1
      ⟨w228282.v708981 (w228282.w343542 S), Submodule.subset_span ⟨S, s1, by ext; simp [w228282.v708981, w228282.w343542]⟩, rfl⟩))
  obtain ⟨W', w747348, w583709, w462446, w810668⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans w223984.1.2) le.1.2)
  obtain ⟨W'', w623347, -, w355749, w331617⟩ := du _ _ s₀ (int _ _ w.1.1 w747348.1) (Set.subset_inter w990987 (v1.trans w583709))
  have w709898 : W ⊆ W' := (eq₁ _ _ w623347 w.1 (w355749.trans Set.inter_subset_left) (by omega)).ge.trans (w355749.trans Set.inter_subset_right)
  have d₃ := w156225 (X := B.X r) (𝓕 := w357546 (w228768 𝒟.θ θ)) (w060384 := w930344 M 𝔲) ⟨l, x, n, ul, rfl⟩ (w462446.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ w617143 w020316).2
  have w207706 := (a0 l x n).2
  have w816711 := (a0 l₀ y₀ w617143).2
  have w337210 := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' w747348 (w709898.ssubset_of_ne ne) (w462446.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion w223984 m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ w617143 w020316).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, w462446.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end w175273
