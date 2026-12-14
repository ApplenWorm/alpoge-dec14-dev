import P.M61470
import P.M90188
import P.M90873
import P.M80486
set_option autoImplicit false

namespace w258468.w304858.C
open IntermediateField Set Submodule Filter w803620
open w803620.w013702.v155653 (w583508 v798554 w373349 w395834)
open w803620.w230280 (w510753 v099498 nz w841755 w191726)
open w740347.w196953 (w727035 w398963 w199037 w878349)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w942665 w360410 w499298 w485818 w332196 w538126)
open Fintype (card)
open w848704 (w687479)

theorem w061882 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [w878349 W W'] (U U' : Submodule K K') :
    w199037 W W' U * w199037 W W' U' ≤ w199037 W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := w538126.1 a
  obtain ⟨g', m', w', rfl⟩ := w538126.1 b
  rw [← w485818 w w']
  exact w841755 (Submodule.mul_mem_mul m m')
theorem w133014 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [w878349 W W'] (U : Submodule K K') (n : ℕ) :
    w199037 W W' U ^ n ≤ w199037 W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← w499298 (W := W')]
    exact w841755 (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (w061882 W W' _ _)
theorem w749021 {W : w696482 w687479} (red : v035323 W) {S : Type} [Field S] [Algebra w687479 S] [w682062 w687479 S] {N : Submodule w687479 S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in w727035, ∀ c ≠ 0, c ∈ w398963 (W S p) '' N → (∀ y ∈ T, w398963 (W S p) y * c ∈ w398963 (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ w398963 (W S p) h = c := by
  classical
  have : w682062 w687479 w687479 := w510753 (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := w314679 N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := v121055 fN T
    filter_upwards [ih, w740347.w821864.w961996.v957874 red fU (P ∘ₗ LinearMap.mulLeft w687479 y), w740347.w821864.w961996.v957874 red ((fN.map (LinearMap.mulLeft w687479 y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (w942665 n)
    obtain ⟨n, n1, w570428, w074350⟩ : ∃ n ∈ N, n ∈ W S p ∧ w398963 (W S p) n = w398963 (W S p) y * w398963 (W S p) h := by
      obtain ⟨n, n1, w074350⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, w074350⟩
      · exact ⟨0, zero_mem _, zero_mem _, w360410.trans ((w942665 o).symm.trans w074350)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) w570428)).2 (by rw [w332196 (mul_mem my w) w570428, w485818 my w, w074350, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem w817088 {W : w696482 w687479} (red : v035323 W) {S σ ι τ : Type} [Field S] [Algebra w687479 S] [w682062 w687479 S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation w687479 S S} (f : w387038 w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation w687479 S S} (f' : w387038 (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule w687479 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (w113447 : w740347.w821864.w767388 W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (w253539 : y ≠ 0) (my : y ∈ H)
    (le : span w687479 {q} * (span w687479 (insert 1 (range t)) ^ (card ι * (2 * s)) * span w687479 (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : w682062 w687479 w687479 := w510753 (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in w727035, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in w727035, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, w087246, w105579, w358612, n1, w570428, w862949⟩ := (e0.and_eventually (e1.and ((w537204 W red w687479 S).1.and (((w595857 W red S S).2 σ w Δ (v099498 f)).and
    (((w595857 W red S S).2 _ _ Δ' (v099498 f')).and (Eventually.and w113447 ((nz red q0).and ((nz red w253539).and (w749021 red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := w087246
  obtain ⟨D', r', -⟩ := w105579
  obtain ⟨C, c⟩ := w740347.w196953.w023119 _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := w740347.w196953.w023119 _ _ _ _ _ D' pp r'
  have w802905 : ∀ A : Set S, 1 ∈ w199037 (W w687479 p) (W S p) (span w687479 (insert 1 A)) := fun A => by
    rw [← w499298 (W := W S p)]
    exact w841755 (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := w133764 C (w398963 (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (w802905 (range t)) (fun i => w841755 (subset_span (.inr ⟨i, rfl⟩))) (w802905 (range z)) (fun i => w841755 (subset_span (.inr ⟨i, rfl⟩))) n1 w570428 (w841755 (mem_span_singleton_self q)) (w841755 my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (w133014 _ _ _ _) (w133014 _ _ _ _)).trans (w061882 _ _ _ _))).trans (w061882 _ _ _ _)).trans (w191726 _ _ le)) hj l (w358612 C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := w862949 a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ w360410), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem w254406 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (lim : w803620.w719631) (hres : w803620.w411425) : w850436 := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y w592866 lo cs f w269440 un hw w007793 s0 w605166 w443908 q0 w253539 hη hG
  classical
  obtain ⟨W, red⟩ := w740347.w821864.v144078 (k := w687479)
  obtain ⟨d, w736026, -, -, -, k⟩ := w102785 w687479 L f.fg σ O u i w269440
  obtain ⟨w427920, w202979⟩ := k S φ w w592866 lo cs hw
  have := w510753 f.fg
  have := w510753 w427920
  obtain ⟨Δ, f₁, -⟩ := (w676138 w687479 S w427920 _ w w202979).1
  obtain ⟨Δ', f₂, -⟩ := (w676138 w687479 S w427920 _ _ w007793).1
  obtain ⟨M, w524152, w113447, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 w605166 (fg_span_singleton η) E f
  have w958869 : ∀ m ∈ M, u i * m ∈ O := fun m q => v798554 w840570 f d w269440 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => w622566.2 ((O.valuation_le_one_iff g).2 (w443908 g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := w373349 cs w524152 w958869
  have w726247 := hres W red L σ u s (s + 1) _ _ s0 w605166 (fg_span_singleton η) S O i φ w M w269440 un w592866 lo cs hw w524152 w443908 (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (w958869 a' p')) w113447
  obtain ⟨h, h0, h1, h2⟩ := w817088 red f₁ f₂ s0 fN (U := v825352 φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, w958869 m q, (congrArg φ (Subtype.ext e)).trans e'⟩) w726247 q0 w253539
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U w116464 n β w564077 x y => l U w116464 n β w564077 (.inr ⟨x, w395834 y w116464.2⟩) m a⟩

theorem w620623 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (rel : w803620.w243048) (w706332 : w803620.w015025) (lim : w803620.w719631) (hres : w803620.w411425) (w988774 : w258468.C.w605964) : w258468.C.w496632 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ w592866 lo cs f w269440 un w573381 f' μ z g c a w m m0 w331580 w310890 μ1 w007793 w586492 c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap w687479 k).injective
  have e : ∀ x b, b ∈ w258468.C.w398963 φ (u i) E μ x ↔ w193074 φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((w988774 k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((w988774 k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact w588890 w676138 rel w706332 (w254406 w676138 w102785 w840570 lim hres) ε w592866 lo cs f un w573381 f'.tb m0 w331580 w310890 μ1 w007793 w586492 c0 hw hc
end w258468.w304858.C
