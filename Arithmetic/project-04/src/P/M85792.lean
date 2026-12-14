import P.M84923
import P.M67468
import P.M81222

set_option autoImplicit false
noncomputable section
namespace w258468.w496427.V
open w955610 Submodule Set Filter w803620 w803620.w707098
open Fintype (card)
open w740347.w196953 (w033648 w727035 w452652 w398963 w878349 w199037 w023119)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w538126 w485818 w364730)
open w740347.w821864.w314287 (w315637 w910035 w888474 w138166 w909459 w499298)
open w848704 (w687479)
open w232442.w338631 (nz w133014 w678029)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Algebra Ω L] [Algebra w687479 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def w213904 (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [w878349 (W Ω p) (W R p)], (w452652 (W R p) →+ w452652 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] C j, w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def w056596 (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  w213904 W t y s r fun p _ C j => ∀ g ∈ w199037 (W Ω p) (W R p) U ^ (a * j) * w199037 _ _ H, C g ∈ w199037 (W Ω p) (W R p) V
variable {W : w696482 w687479} {ι : I → R →ₐ[Ω] L} [IsScalarTower w687479 Ω R] [IsScalarTower w687479 Ω L] [w682062 w687479 Ω] [w682062 w687479 R] [w682062 w687479 L] {t : τ → Ω} {y : κ → R}
theorem w884758 (lim : w719631) (hW : v035323 W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, w927134 Ω O → ∀ m g γ, w588642 D₁ O m g γ ↔ w588642 D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (w279730 : H.FG) (w013148 : U ≤ w392597 D s)
    (w844682 : H ≤ w392597 D ((r + 1) * a + 1)) : w056596 W t y s r a U H (w392597 D (a + 1)) := by
  obtain ⟨v, w600593, rfl⟩ := fg_def.1 fU
  obtain ⟨h, w941228, rfl⟩ := fg_def.1 w279730
  have w298886 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := w687479) w298886).pow n
  have f2 := (fg_span (R := w687479) w600593).pow a
  obtain ⟨M, -, w113447, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span w941228)) D₁ f₁
  have w704916 : ∀ g ∈ M, g ∈ w392597 D (a + 1) := fun g hg => w566685.2 fun O o => (rel O o _ _ _).1 (by
    have o' : w927134 w687479 O := o.v105279
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨w182585 t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (w566685.1 (w013148 (subset_span hx)) O o),
        w678029 t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (w566685.1 (w844682 (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold w056596 w213904
  unfold w740347.w821864.w767388 at w113447
  filter_upwards [w113447, (w537204 W hW w687479 R).1, (w537204 W hW w687479 Ω).1, (w595857 W hW Ω R).2 τ t D₀ (v099498 f₀), w138166, ((w537204 W hW w687479 R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((w537204 W hW w687479 R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span w941228)).1, w888474 w537204 hW w687479 w298886 (card τ * s), w888474 w537204 hW w687479 w298886 (card τ * (r + 1)),
    w888474 w537204 hW w687479 w600593 a, (w537204 W hW w687479 R).2.2.1 _ w941228, (w537204 W hW Ω R).2.2.1 _ w600593, (w537204 W hW Ω R).2.2.1 _ w941228] with p w113447 w802905 w538570 f2 hp w747348 w583709 w462446 w810668 w623347 w355749 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := w023119 p _ _ τ _ E hp f2
  have e1 : w398963 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 _ ∘ t)) := by
    rw [image_insert_eq, w499298, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (w315637 _ _).symm)
  rw [c1.1, c2.1] at hg
  refine w803620.w897264.w002082 (k := w452652 (W w687479 p)) p C hC.lin (w398963 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := w113447 C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [w747348.1, w583709.1, w462446, w810668, w623347, w355749.1, w180622, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', w704916 x' hx', e⟩
theorem w983981 (hW : v035323 W) (t : τ → Ω) {M 𝒦 B : Submodule w687479 L} (w524152 : M.FG) (w134711 : 𝒦.FG) (hB : B = span w687479 (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in w727035, ∀ [w878349 (W w687479 p) (W L p)] [w878349 (W Ω p) (W L p)] j, p = s * j + (r + 1) → w199037 (W w687479 p) (W L p) (M ^ a * B ^ (q * s)) ^ j * w199037 _ _ (𝒦 * B ^ (q * r)) =
      span (w452652 (W w687479 p)) (insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W L p)) ∘ w398963 _ ∘ t))) ^ (q * (p - 1)) * (w199037 _ _ M ^ (a * j) * w199037 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have w953869 : B.FG := hB ▸ fg_span f
  filter_upwards [((w537204 W hW w687479 L).2.2.2 _ _ (w524152.pow a) (w953869.pow (q * s))).1, ((w537204 W hW w687479 L).2.2.2 _ _ w134711 (w953869.pow (q * r))).1, w115084 hW w524152 a, w115084 hW w953869 (q * s),
    w115084 hW w953869 (q * r), (w537204 W hW w687479 L).2.2.1 _ f] with p a1 a2 w747348 w583709 w462446 c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have w694113 : w199037 (W w687479 p) (W L p) B = span (w452652 (W w687479 p)) (insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W L p)) ∘ w398963 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, w499298, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (w315637 _ _).symm)
  rw [e1, a1.1, a2.1, w747348, w583709, w462446, w694113]
  exact w651116 _ _ _ _ _ _ _ _
theorem v122109 (w715666 : w743359) (lim : w719631) (hW : v035323 W) {D₀ D₁ D₂} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : w387038 (k := w687479) (Z t y ι) D₂) (un : ∀ D, w387038 (k := w687479) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule w687479 L} (fU : U.FG) (w413455 : K.FG) (w249025 : V.FG)
    (w524152 : M.FG) (w134711 : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : w056596 W t y s r a U K V) (w807320 : span Ω (𝒦 : Set L) = pm ι K)
    (w510597 : ∀ g ∈ 𝒦, w767388 w687479 t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, w767388 w687479 t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule w687479 L, M'.FG ∧
      (∀ g ∈ M', w767388 w687479 t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ w213904 W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ w199037 (W Ω p) (W R p) V, w446596 p (w398963 _ ∘ y) C (span _ (w398963 (W R p) '' G) ^ (a * j) * w199037 _ _ K) F → w591806 W ι p G M → w591806 W ι p (v379560 W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span w687479 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have w953869 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := w983981 hW t w524152 w134711 hB s (card τ) r a
  have cr := w133764 w715666 hW f₀ f₁ f₂
  obtain ⟨M', w502598, w603786, w544947, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((w524152.pow a).mul (w953869.pow (card τ * s))) (w134711.mul (w953869.pow (card τ * r))) D₂ f₂
  unfold w056596 w213904 at cl
  unfold w213904
  have w013148 := w544947 Ω (pm ι V) (w909459 Finset.univ fun i => w249025.map (ι i).toLinearMap) (by
    unfold w740347.w821864.w767388
    filter_upwards [w123296 Ω R L hW, hom ι hW, cr, ke, cl, w294552 ι hW w249025, w294552 ι hW fU, w294552 ι hW w413455, w139160 Ω hW w134711] with p o hm cr ke cl bV w091210 w892533 w279451 _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := w731930 (W w687479 p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (v537254 ι' (w398963 _ ∘ t) (M := w199037 (W w687479 p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := w538126.1 x
        exact w538126.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (w091210 ι' h).le) (Eq.trans w279451 (by rw [w807320]; exact w892533 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := w538126.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', w502598, fun g hg => ⟨fun D w900527 O w726233 => ?_, w013148 hg⟩, ?_⟩
  · rw [un D w900527]
    refine w455305 w726233.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O w726233) (fun g x => w510597 g x D₂ f₂ O w726233) fun β w277002 h => val O w726233 a β w277002 h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold w740347.w821864.w767388 at w603786
    filter_upwards [w123296 Ω R L hW, hom ι hW, cr, ke, w294552 ι hW w413455, w139160 Ω hW w134711, w603786] with p o hm cr ke w892533 w279451 w656176 _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := w731930 (W w687479 p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (w859727 h h' lF)
    have w659517 := w728920 ι' (w398963 (W R p)) (fun g => w398963 (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (w364730 _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (w452652 (W Ω p)) (w398963 (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on w659517
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ w199037 (W w687479 p) (W L p) M, span (w452652 (W Ω p)) (M₀ : Set (w452652 (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ w199037 _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) w659517.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * w199037 _ _ 𝒦) on.2 (by rw [w538789, e₀, w279451, w807320, w892533 ι' h, w898319])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), w656176 C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem v817048 (hW : v035323 W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (w249025 : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (w413455 : ∀ i ≤ n, K i ≠ ⊥) (ch : v887503 (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (w513829 : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), w056596 W t y s (s * (N + i)) a U (K i) V) : w213904 W t y s 0 fun p _ C _ => ∀ G ≤ w199037 (W Ω p) (W R p) U,
      w199037 (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ w199037 (W Ω p) (W R p) V,
        w446596 p (w398963 _ ∘ y) C (G ^ (a * j) * w199037 _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (w398963 (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 w249025
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η w305028 w449444 using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (w413455 i i.is_le)
  have w387513 := (finite_range z).insert 1
  unfold w056596 w213904 at cl
  unfold w213904
  filter_upwards [eventually_all.2 cl, (w537204 W hW w687479 Ω).1, (w537204 W hW w687479 R).1, w138166, (w595857 W hW Ω R).2 τ t D₀ (v099498 f₀), (w595857 W hW R R).2 _ _ D₁ (v099498 f₁),
    (w595857 W hW R R).2 _ _ D₃ (v099498 f₃), (w537204 W hW Ω R).2.2.1 _ (finite_range g), w910035 w537204 hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (w449444 i), nz hW r,
    w133014 hW (fg_span (R := Ω) w387513) (fg_span_singleton ρ) J, (w537204 W hW Ω R).2.2.1 _ w387513, (w537204 W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : w727035 ≤ atTop)] with p c1 w802905 w538570 pp w456038 w475049 w303567 w504903 w091210 w987726 w354928 w747348 w583709 w462446 w553964 _ C j hC hp G w570789 w804524
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E₀, g₀, -⟩ := w456038
  obtain ⟨Δ, f, hΔ⟩ := w475049
  obtain ⟨w364811, g₃, -⟩ := w303567
  obtain ⟨C₃, w512983⟩ := w023119 p (w452652 (W w687479 p)) _ _ _ w364811 pp g₃
  have := w731930 (W w687479 p) (W Ω p) (W R p)
  have w337609 : ∀ y : κ → R, w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 (W Ω p) ∘ t) (w398963 (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(w315637 _ _).symm, rfl]
  rw [w337609] at f hC w512983
  have w951878 : w199037 (W Ω p) (W R p) V = span _ (range (w398963 (W R p) ∘ g)) :=
    (congrArg (w199037 (W Ω p) (W R p)) hg.symm).trans (w504903.1.trans (congrArg (span _) (range_comp _ _).symm))
  have w841755 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → w398963 _ a * w398963 _ b ∈ w199037 (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, w485818 p q⟩
  have w466077 := w091210
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at w466077
  rw [w747348, w583709.1, w462446.1, image_singleton, image_insert_eq, w499298, ← range_comp] at w804524
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans w553964).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, w838305⟩ := w232442.w897264.w280832 p (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := w838305 (G ^ a) (w199037 _ _ V) (fun i => w199037 _ _ (K i)) n (j + n) (by rw [w951878]; exact fg_span (finite_range _))
    (by rw [w951878]; exact ((finrank_range_le_card (w398963 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v w573381 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := w538126.1 (w466077.ge (pow_le_pow_left' w570789 a w573381))
      obtain ⟨η, e1, e2, rfl⟩ := w538126.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨w841755 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨w841755 (hΔ _ v v2).1 e2 (a2 a).1, w841755 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' w570789 _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := w506588 C lin w512983.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) w354928) (w987726 ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, v674267 C lin _ w804524 (w521833 (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans w553964) w513829) (show _ ∈ w199037 (W Ω p) (W R p) (K i) from subset_span ⟨_, w305028 ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end w258468.w496427.V
