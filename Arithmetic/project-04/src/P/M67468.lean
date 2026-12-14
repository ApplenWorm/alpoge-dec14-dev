import P.M49059
import P.M83188
import P.M69922
import P.M67370

set_option autoImplicit false
noncomputable section
namespace w232442.w338631
open w955610 Submodule Set Filter w803620 w803620.w707098 Pointwise
open w740347.w196953 (w033648 w727035 w452652 w398963 w878349 w199037 w023119)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w538126 w485818)
open w740347.w821864.w314287 (w315637 w806458 w910035 w888474 w138166 w909459 w499298)
open w848704 (w687479)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Algebra Ω L] [Algebra w687479 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def w647542 (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [w878349 (W Ω p) (W R p)], (w452652 (W R p) →+ w452652 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] C j, w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def w056596 (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  w647542 W t y m fun p _ C j => ∀ g ∈ w199037 (W Ω p) (W R p) U ^ j * w199037 _ _ H, C g ∈ w199037 (W Ω p) (W R p) V
variable {W : w696482 w687479} {ι : I → R →ₐ[Ω] L} [IsScalarTower w687479 Ω R] [IsScalarTower w687479 Ω L] [w682062 w687479 Ω] [w682062 w687479 R] [w682062 w687479 L] {t : τ → Ω} {y : κ → R}
theorem w884758 (lim : w719631) (hW : v035323 W) {D₀ D₁} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (w600593 : v.Finite)
    (w941228 : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, w927134 w687479 O → w779333 D₁ O m (span w687479 (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span w687479 v)
      (span w687479 (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span w687479 h) g) → g ∈ V) : w056596 W t y m (span Ω v) (span Ω h) V := by
  have w298886 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := w687479) w298886).pow n
  obtain ⟨M, -, w113447, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span w600593)) ((f1 (Fintype.card τ)).mul (fg_span w941228)) D₁ f₁
  have w704916 : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold w056596 w647542
  unfold w740347.w821864.w767388 at w113447
  filter_upwards [w113447, (w537204 W hW w687479 R).1, (w537204 W hW w687479 Ω).1, (w595857 W hW Ω R).2 τ t D₀ (v099498 f₀), w138166, ((w537204 W hW w687479 R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span w600593)).1,
    ((w537204 W hW w687479 R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span w941228)).1, w888474 w537204 hW w687479 w298886 (Fintype.card τ * m), w888474 w537204 hW w687479 w298886 (Fintype.card τ),
    (w537204 W hW w687479 R).2.2.1 _ w600593, (w537204 W hW w687479 R).2.2.1 _ w941228, (w537204 W hW Ω R).2.2.1 _ w600593, (w537204 W hW Ω R).2.2.1 _ w941228] with p w113447 w802905 w538570 f2 hp w747348 w583709 w462446 w810668 w623347 w355749 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := w023119 p _ _ τ _ E hp f2
  have e1 : w398963 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 _ ∘ t)) := by
    rw [image_insert_eq, w499298, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (w315637 _ _).symm)
  rw [c1.1, c2.1] at hg
  refine w803620.w897264.w002082 (k := w452652 (W w687479 p)) p C hC.lin (w398963 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := w113447 C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [w747348.1, w583709.1, w462446, w810668, w623347.1, w355749.1, v294300, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', w704916 x' hx', e⟩
theorem w983981 (hW : v035323 W) (t : τ → Ω) {M B : Submodule w687479 L} (𝒦 : Submodule w687479 L) (w524152 : M.FG) (hB : B = span w687479 (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in w727035, ∀ [w878349 (W w687479 p) (W L p)] [w878349 (W Ω p) (W L p)] j, p = m * j + 1 → w199037 (W w687479 p) (W L p) (M * B ^ (q * m)) ^ j * w199037 _ _ 𝒦 =
      span (w452652 (W w687479 p)) (insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W L p)) ∘ w398963 _ ∘ t))) ^ (q * (p - 1)) * (w199037 _ _ M ^ j * w199037 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have w953869 : B.FG := hB ▸ fg_span f
  filter_upwards [((w537204 W hW w687479 L).2.2.2 _ _ w524152 (w953869.pow (q * m))).1, w115084 hW w953869 (q * m), (w537204 W hW w687479 L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have w694113 : w199037 (W w687479 p) (W L p) B = span (w452652 (W w687479 p)) (insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W L p)) ∘ w398963 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, w499298, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (w315637 _ _).symm)
  rw [e1, a.1, b, w694113]
  exact w651116 _ _ _ _ _ _
theorem v122109 (w715666 : w743359) (lim : w719631) (hW : v035323 W) {D₀ D₁ D₂} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : w387038 (k := w687479) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule w687479 L} (fU : U.FG) (w279730 : H.FG) (w249025 : V.FG) (w200864 : 𝒰.FG) (w134711 : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (w669385 : span Ω (𝒰 : Set L) = pm ι U) (w807320 : span Ω (𝒦 : Set L) = pm ι H) (cl : w056596 W t y m U H V) : ∃ M : Submodule w687479 L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, w927134 w687479 O → w779333 D₂ O m (𝒰 * span w687479 (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      w647542 W t y m fun p _ C j => ∀ F ≤ w199037 (W Ω p) (W R p) V, w446596 p (w398963 _ ∘ y) C (w199037 _ _ U ^ j * w199037 _ _ H) F → w591806 W ι p (v379560 W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span w687479 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have w953869 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := w983981 hW t 𝒦 w200864 hB m (Fintype.card τ)
  have cr := w133764 w715666 hW f₀ f₁ f₂
  obtain ⟨M, w524152, w285131, w544947, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (w200864.mul (w953869.pow (Fintype.card τ * m))) w134711 D₂ f₂
  unfold w056596 w647542 at cl
  unfold w647542
  have w013148 := w544947 Ω (pm ι V) (w909459 Finset.univ fun i => w249025.map (ι i).toLinearMap) (by
    unfold w740347.w821864.w767388
    filter_upwards [w123296 Ω R L hW, hom ι hW, cr, ke, cl, w294552 ι hW w249025, w294552 ι hW fU, w294552 ι hW w279730, w139160 Ω hW w200864, w139160 Ω hW w134711] with p o hm cr ke cl bV w091210 w258098 bu w279451 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := w731930 (W w687479 p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (v537254 ι' (w398963 _ ∘ t) (M := w199037 (W w687479 p) (W L p) 𝒰)
      (Eq.trans bu (by rw [w669385]; exact w091210 ι' h)).le (Eq.trans w279451 (by rw [w807320]; exact w258098 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := w538126.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, w524152, fun g hg => ⟨w013148 hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold w740347.w821864.w767388 at w285131
  filter_upwards [w123296 Ω R L hW, hom ι hW, cr, ke, w294552 ι hW fU, w294552 ι hW w279730, w139160 Ω hW w200864, w139160 Ω hW w134711, w285131] with p o hm cr ke w091210 w258098 bu w279451 w656176 _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := w731930 (W w687479 p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (w859727 h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (w199037 _ _ 𝒰 ^ j * w199037 _ _ 𝒦) on.2 (by rw [w538789, bu, w279451, w669385, w807320, w091210 ι' h, w258098 ι' h, w898319])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), w656176 C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : v035323 W) {a : R} (h : a ≠ 0) : ∀ᶠ p in w727035, w398963 (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := w485818 m m'
  rw [mul_inv_cancel₀ h, w499298] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem w133014 (hW : v035323 W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)], w199037 (W Ω p) (W R p) (U ^ j * K) = w199037 _ _ U ^ j * w199037 _ _ K := by
  filter_upwards [w910035 w537204 hW (Finset.range j) fun _ => f, ((w537204 W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem v817048 (w280832 : w123404) (hW : v035323 W) {D₀ D₁} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (w249025 : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (w413455 : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : v887503 (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), w056596 W t y m U (U ^ (n - i) * K i) V) :
    w647542 W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ w199037 (W Ω p) (W R p) V, w446596 p (w398963 _ ∘ y) C (w199037 _ _ U ^ j * w199037 _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (w398963 (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 w249025
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η w305028 w449444 using fun i : Fin (n + 1) => o097893 y r hρ (w413455 i i.is_le).2 (n - i)
  have w387513 := (finite_range y).insert 1
  unfold w056596 w647542 at cl
  unfold w647542
  filter_upwards [eventually_all.2 cl, (w537204 W hW w687479 Ω).1, (w537204 W hW w687479 R).1, w138166, (w595857 W hW Ω R).2 τ t D₀ (v099498 f₀), (w595857 W hW R R).2 _ _ D₁ (v099498 f₁),
    (w537204 W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => w133014 hW fU (w413455 i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (w449444 i), nz hW r,
    w133014 hW (fg_span (R := Ω) w387513) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (w537204 W hW Ω R).2.2.1 _ w387513, (w537204 W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 w802905 w538570 pp w456038 w475049 w504903 w892533 w987726 w354928 w747348 w583709 w462446 _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E₀, g₀, -⟩ := w456038
  obtain ⟨Δ, f, hΔ⟩ := w475049
  have := w731930 (W w687479 p) (W Ω p) (W R p)
  have w337609 : w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 (W Ω p) ∘ t) (w398963 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(w315637 _ _).symm, rfl]
  rw [w337609] at f hC
  have w951878 : w199037 (W Ω p) (W R p) V = span _ (range (w398963 (W R p) ∘ g)) :=
    (congrArg (w199037 (W Ω p) (W R p)) hg.symm).trans (w504903.1.trans (congrArg (span _) (range_comp _ _).symm))
  have w841755 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → w398963 _ a * w398963 _ b ∈ w199037 (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, w485818 p q⟩
  have e : ∀ i : Fin (n + 1), w199037 (W Ω p) (W R p) U ^ (j + n - i) * w199037 _ _ (K i) = w199037 _ _ U ^ j * w199037 _ _ (U ^ (n - i) * K i) := fun i => by
    rw [w892533 i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have w804524 : span (w452652 (W Ω p)) {w398963 (W R p) ρ} * span _ (insert 1 (range (w398963 (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ w199037 (W Ω p) (W R p) U := by
    have : w199037 (W Ω p) (W R p) _ ≤ w199037 (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [w747348, w583709.1, w462446.1, image_singleton, image_insert_eq, w499298, ← range_comp, mul_comm] at this
  obtain ⟨x1, w838305⟩ := w280832 p (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := w838305 (w199037 _ _ U) (w199037 _ _ V) (fun i => w199037 _ _ (K i)) n (j + n) (by rw [w951878]; exact fg_span (finite_range _))
    (by rw [w951878]; exact ((finrank_range_le_card (w398963 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v w573381 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := w538126.1 w573381
      obtain ⟨η, e1, e2, rfl⟩ := w538126.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨w841755 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨w841755 (hΔ _ v v2).1 e2 (a2 a).1, w841755 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j w354928) (w987726 i))
  exact ⟨i, F, lF, on, _, h0, v674267 C lin _ w804524 hp pp.two_le (show _ ∈ w199037 (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, w305028 i, rfl⟩) on.1 c α⟩
end w232442.w338631
