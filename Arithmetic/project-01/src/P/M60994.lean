import P.M56085
import P.M77405
import P.M56610

set_option autoImplicit false
noncomputable section
namespace w803620.w263978
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w740347.w821864.w314287 (w888474 w315637 w806458 w499298 w138166)
open w848704 (w687479)
open w803620.w897264 (w711833 w002082 v294300)
theorem w332661 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    w588642 D O m (g * π ^ q) 1 ↔ w588642 D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => w435586 _ n g q _
theorem w212632 (w676138 : w803620.w846000) (w072722 : w803620.w243048) (lim : w803620.w719631) : w803620.w169621 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ w442252 tb w971534 _ _ W hW m m1 N ρ V K w249025 hV hK
  have w537204 : w740347.w821864.w705646 w687479 := w740347.w821864.w537204
  have w971688 : v021549 w687479 R := w442252.trans w971534.fg
  have _b := w711833 w442252
  have _c := w711833 w971688
  obtain ⟨D', w001209, -⟩ := (w676138 w687479 R w971688 (τ ⊕ κ) _ (w398686 tb w971534.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (w676138 w687479 Ω w442252 τ t tb).1
  have rel := (w072722 w687479 Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr w001209 w971534 (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, w600593, rfl⟩ := Submodule.fg_def.1 w249025
  have w298886 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] C j J, w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ w199037 (W Ω p) (W R p) (span Ω v) ^ (J - i) * w199037 _ _ (K i), C g ∈ w199037 (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, w665339, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := w687479) w298886).pow n
    have f2 := fun n => (fg_span (R := w687479) w600593).pow n
    have w207706 := (f2 e).mul (fg_span w665339)
    obtain ⟨M, -, w113447, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul w207706) D' w001209
    have w704916 : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (w332661 u.1).2 ((rel O o _ _ _).1 (by
      have o' : w927134 w687479 O := o.v105279
      have t0 : span w687479 (insert 1 (range (algebraMap Ω R ∘ t))) ≤ w404386 D' 0 1 w687479 o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [w622566.2 (map_one _).le, w622566.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span w687479 v ≤ w404386 D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.v122109 O))) w687479 o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((w332661 u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have w579066 : span w687479 w ≤ w404386 D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.v122109 O))) w687479 o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((w332661 u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := w610450 (w601208 t0 (Fintype.card τ * (a + 1))) (w601208 v0 a)
      have g2 := w610450 (w601208 t0 (Fintype.card τ * r)) (w610450 (w601208 v0 e) w579066)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.v122109 O = 0
      · simp only [w408754 (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, w977503 _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [w113447, (w537204 W hW w687479 R).1, (w537204 W hW w687479 Ω).1, (w740347.w821864.w595857 W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.v709014⟩, w138166,
      (eventually_ge_atTop r).filter_mono (inf_le_left : w727035 ≤ atTop), ((w537204 W hW w687479 R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((w537204 W hW w687479 R).2.2.2 _ _ (f1 (Fintype.card τ * r)) w207706).1, ((w537204 W hW w687479 R).2.2.2 _ _ (f2 e) (fg_span w665339)).1, w888474 w537204 hW w687479 w298886 (Fintype.card τ * (a + 1)),
      w888474 w537204 hW w687479 w298886 (Fintype.card τ * r), w888474 w537204 hW w687479 w600593 a, w888474 w537204 hW w687479 w600593 e, (w537204 W hW w687479 R).2.2.1 w w665339, (w537204 W hW Ω R).2.2.1 v w600593,
      (w537204 W hW Ω R).2.2.1 w w665339] with p w113447 w802905 w538570 fr hp pr w747348 w583709 w462446 w810668 w623347 w355749 w331617 w709898 c1 c2 _ C j J hC hj w513829 g hg
    obtain ⟨⟨_⟩, _, _⟩ := w802905
    obtain ⟨⟨_⟩, -⟩ := w538570
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := w740347.w196953.w023119 p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have w585370 : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at w513829
      omega
    have e1 : w398963 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 _ ∘ t)) := by
      rw [image_insert_eq, w499298, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (w315637 _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine w002082 (k := w452652 (W w687479 p)) p C hC.lin (w398963 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := w113447 C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [w747348.1, w583709.1, w462446.1, w810668, w623347, w355749, w331617, w709898.1, v294300, e1, ← p1, ← w585370]
      exact hx)
    exact subset_span ⟨x', w704916 x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end w803620.w263978
