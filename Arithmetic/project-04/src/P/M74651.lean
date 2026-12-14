import P.M86379
set_option autoImplicit false

namespace w740347.w821864.w138145
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem w964683 (a b : L) : w081230 α (a + b) = w081230 α a + w081230 α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem w914740 (c : K) (a : L) : w081230 α (α c * a) = c * w081230 α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem w895951 {W : w696482 𝕜} (r : v035323 W) [Algebra 𝕜 K] [w682062 𝕜 K] [Algebra 𝕜 L] [w682062 𝕜 L]
    (c : ∀ q, α (algebraMap 𝕜 K q) = algebraMap 𝕜 L q) {g : L} (h : w081230 α g ≠ 0) : ∀ᶠ p in w727035, ∃ β, w139207 (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, w081230 α a ∈ W K p ∧ w081230 β (w398963 _ a) = w398963 _ (w081230 α a) := by
  letI := α.toAlgebra
  haveI : IsScalarTower 𝕜 K L := .of_algebraMap_eq fun q => (c q).symm
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(w595857 W r K L).1 fd, r.map K L ⟨α, c⟩] with p h1 h2
  obtain ⟨β, e⟩ := w589670 α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : w696482 𝕜) {ν : w536022} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R]
  [Algebra Ω R] [Algebra Y R] (S : w224615 ν Ω Y R)
structure w583508 (p : ℕ) [w878349 (W Ω p) (W R p)] (S' : w224615 ν (w452652 (W Ω p)) (w452652 (W Y p)) (w452652 (W R p))) : Prop where
  y : S'.y = w398963 _ ∘ S.y
  x : S'.x = w398963 _ ∘ S.x
  φ : ∀ a, S'.φ (w398963 _ a) = w398963 _ (S.φ a)
  lam : S'.lam = w398963 _ S.lam ∧ w398963 (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (w398963 _ g) = w398963 _ (S.τ g)
variable (ν Ω Y R) in
abbrev w387038 := ∀ (p : ℕ) [w878349 (W Ω p) (W R p)] [w878349 (W Y p) (W R p)], w224615 ν (w452652 (W Ω p)) (w452652 (W Y p)) (w452652 (W R p)) →
  Submodule (w452652 (W Ω p)) (w452652 (W R p))
def G (U : Submodule Ω R) (f : w387038 W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Y p) (W R p)] S', w583508 W S p S' → f p S' = w199037 _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : w387038 W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Y p) (W R p)] S', w583508 W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact w191726 l
variable [w682062 𝕜 Ω] [w682062 𝕜 R] [IsScalarTower 𝕜 Ω R] (w537204 : w705646 𝕜) (r : v035323 W)
include w537204 r
theorem w347691 {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)] [w878349 (W Y p) (W R p)] S', w583508 W S p S' → f p S' = span _ (w398963 _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (w537204 W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem w307346 (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((w537204 W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem w363807 (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((w537204 W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem w346211 (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact w347691 w537204 r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, w499298])
  | succ n ih => simpa only [pow_succ] using w307346 w537204 r ih h
theorem w931502 (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine w347691 w537204 r (n.image _) ?_
  filter_upwards [h.2, (w537204 W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := w243251 d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * w398963 _ g) = w398963 _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← w772333 d.lam.2, ← w606341 i, ← w485818 (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem w913019 : G W S S.V fun _ _ _ S' => S'.V :=
  w347691 w537204 r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [w224615.V, d.x, Set.range_comp])
theorem w708813 (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := w346211 w537204 r (w913019 S w537204 r) n
theorem w754817 : G W S S.P fun _ _ _ S' => S'.P :=
  w347691 w537204 r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [w224615.P, d.y, Set.image_insert_eq, w499298, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => w315637 _))
theorem w041268 : G W S S.w760416 fun _ _ _ S' => S'.w760416 := by
  refine w347691 w537204 r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [w224615.w760416, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, w485818 (w527494 d.lam.2) (m i)]
theorem w327371 (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => w708813 S w537204 r _
  | succ n ih => exact fun a => w363807 w537204 r (w708813 S w537204 r _) (w931502 w537204 r (ih _) a)

end
end w740347.w821864.w138145
namespace w740347.w821864
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open w138145 Filter Submodule
theorem w124419 (w537204 : w705646 𝕜) : w830746 𝕜 := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S ok w338389 => by
  haveI := w506339 (𝕜 := 𝕜)
  obtain ⟨t₁, t₂, t₃⟩ := ok.tow
  haveI : IsScalarTower 𝕜 Ω R := .of_algebraMap_eq fun q => by
    rw [IsScalarTower.algebraMap_apply 𝕜 Y R, IsScalarTower.algebraMap_apply 𝕜 Ω Y, ← IsScalarTower.algebraMap_apply Ω Y R]
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, w271445, hτ⟩ := ok.fr
  obtain ⟨g₀, w586492⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.w455305.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := w338389.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := w708813 S w537204 r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(w595857 W r Ω Ω).2 _ _ _ f₁, (w595857 W r Y Y).2 _ _ _ f₂, (w595857 W r R R).2 _ _ _ f₃,
    w895951 (S.φ : R →+* R) r (S.φ.restrictScalars 𝕜).commutes (hτ g₀ ▸ w586492),
    w916055 r w271445, w916055 r ok.w455305.1, w916055 r w586492, r.mem R g₀, w916055 r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (w537204 W r 𝕜 R).2.2.1 _ (Set.finite_range S.x), (w537204 W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (w537204 W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (w595857 W r Y R).1 fd, (V ν.d).2,
    (V _).le (w307346 w537204 r (w754817 S w537204 r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (w346211 w537204 r (w754817 S w537204 r) j).2,
    (w041268 S w537204 r).le (V _) ok.w455305.2.2.1, (V _).le (w307346 w537204 r (w041268 S w537204 r) (V _)) ok.w455305.2.2.2,
    (eventually_all_finite c).2 fun j k => (w931502 w537204 r (w307346 w537204 r (V _) (w327371 S w537204 r n a)) _).le
      (w307346 w537204 r (V j) (w327371 S w537204 r n a)) (w338389.w006465 j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (w327371 S w537204 r n a).2]
    with p h1 h2 h3 h4 w418732 ul w924294 w894435 w079401 w646542 w456038 w475049 w303567 w824431 w353047 v1 v2 v3 w490815 w269817 v6 w623771 w094963 w224244 _ _ _ _ _ _
  obtain ⟨β, w747348, w583709⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (w452652 (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := w806458 x
    rw [w315637, w747348.2]; exact congrArg _ (S.φ.commutes x)
  let S' : w224615 ν (w452652 (W Ω p)) (w452652 (W Y p)) (w452652 (W R p)) := ⟨w398963 _ ∘ S.t, w398963 _ ∘ S.y, w398963 _ ∘ S.x, w398963 _ ∘ S.m, ⟨β, cm⟩, w398963 _ S.lam,
    ⟨⟨fun g => w081230 β (g / w398963 _ (v511422 D (S.φ ∘ S.z))), fun x y => by rw [add_div, w964683]⟩, fun x g => by
      show w081230 β (x • g / _) = x • w081230 β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← w914740, cm]⟩⟩
  have d : w583508 W S p S' := ⟨rfl, rfl, w747348.2, ⟨rfl, ul⟩, fun g m => by
    show w081230 β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← w772333 w418732, ← w485818 m (w243251 w418732), (w583709 _ (mul_mem m (w243251 w418732))).2]⟩
  have e2 : Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W Y p)) ∘ S'.t) S'.y = w398963 _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [w315637 _, rfl]
  have w694113 : S'.z = w398963 _ ∘ S.z := by rw [w224615.z, e2]; exact funext fun i => w315637 _
  have w683407 : v511422 D' (S'.φ ∘ S'.z) = w398963 _ (v511422 D (S.φ ∘ S.z)) := by
    rw [v511422, v511422, w964449 (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (w646542 j)).1, w694113]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (w646542 j)).2)
  have w384715 := fun U x => ((w537204 W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨w719260 ok.tow.1, w719260 ok.tow.2.1, w719260 ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨w824431, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => w924294 ?_, w490815 S' d, w269817 S' d⟩,
    ⟨w338389.le, fun j k => v6 j k S' d, w398963 _ Δ, ?_, w079401, fun g m => ?_⟩, rfl, rfl, rfl, w224244 S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [w694113]; exact f'
  · rw [w683407]; exact w418732
  · rw [w683407]; rfl
  · rw [d.x, Set.range_comp (w398963 _), ← w456038.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← w499298]; exact w018642 (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, w315637]; exact w018642 (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact w475049.2 ok.top
  · show span _ (Set.range (w398963 _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← w303567.1, ok.bas.2.1, w557385]
  · exact (v1 S' d).ge (w018642 (ok.bas.2.2 l))
  · obtain ⟨g, m1, w066881, rfl⟩ := w384715 _ _ (((v3 j k).1 S' d).le m)
    rw [(w353047.2 g w066881).2, w315637]
    exact ((v3 j k).2 S' d).ge (w018642 (ok.int.2 j k g m1))
  · rw [← d.τ _ w894435, z, LinearMap.zero_apply]
  · exact (w623771 S' d).ge (w018642 d1)
  · obtain ⟨g, m1, w066881, rfl⟩ := w384715 _ _ ((w224244 S' d).le m)
    rw [← w485818 (w527494 w079401) w066881]
    exact (w094963 S' d).ge (w018642 (d3 g m1))
end w740347.w821864
