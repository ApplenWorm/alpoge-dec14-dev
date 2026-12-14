import P.M98976
import P.M89297
import P.M66894
import P.M57298
import P.M69450

namespace w123946

open CategoryTheory AlgebraicGeometry Limits MvPolynomial w217432 v790910
variable {K F : w870640} {A : w589644 K} {B : w589644 F} {ι κ : Type} [Finite ι] [Finite κ]
namespace w583937

theorem v563462 {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def w882657 (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem w362701 (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = w882657 h s := dif_pos h

theorem w378054 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem w450188 {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (w756521 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ w756521 e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem w712389 {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem w153152 {L : Type} [Field L] {X : Over (Spec (.of L))} (c : v209447 X ι)
    (t : T ⟶ Spec (.of w340002)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) w340002) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : w340002 →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = w756521 e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : w340002 →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of w340002)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [w362701 h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (w362701 h _).symm.trans ((w378054 h t le_top _).trans ?_)
    rw [hP]
    exact w450188 e a
  · exact funext fun s => (w362701 h _).symm.trans (w378054 h _ _ _)

theorem w199083 (t : T ⟶ Spec (.of w340002)) [LocallyOfFiniteType t] :
    w329431 {P : Spec (.of w340002) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := v896483 (RingHom.id w340002) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (w588463.w193968 w340002), k⟩

theorem v500185 (t : T ⟶ Spec (.of w340002)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of w340002) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := w199083 t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (w712389 k' s).1 k (h P h1 k')

end w583937

open w583937 w588463

open scoped CategoryTheory.MonObj in
theorem w583937.w119728 {I : Type} [Finite I] (c : v209447 A.X I) {x : w207321 A → I → w340002} (hx : ∀ P, c.w588642 P.v207258 (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) w340002} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : w340002 →+* R) (P Q : w300491 A (e.comp (algebraMap K w340002))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.w588642 (![P, Q, P + Q] j).v207258 (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : w199037 A ⟶ Spec (.of w340002) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of w340002) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (w199037 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : w340002 →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K w340002) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = w756521 e) {P Q : w300491 A i}, w700363 t ha s hs ≫ a = P.hom →
      w700363 t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).v207258 := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (w700363 t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j w630743 w367541 w030712 using hy
  obtain ⟨z, hz⟩ := w153152 (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := v500185 t fun s hs hV => by
    have hs' : s ≫ t = w756521 (RingHom.id w340002) := hs.trans (w193968 w340002).symm
    have k := hf (w433683 K) s hs' (P := v127432 _) (Q := v127432 _) rfl rfl
    generalize v127432 (w700363 t (w433683 K) s hs' ≫ a) = P' at k
    generalize v127432 (w700363 t (w433683 K) s hs' ≫ b) = Q' at k
    have m := fun i => v209447.w588642.w667821 c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := v563462 (RingHom.id w340002) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (v762676 e rfl P) (v762676 e rfl Q)
    ((w270225 _ _ _).trans (w270225 _ _ _).symm)
  have hs : s ≫ t = w756521 e := (pullback.lift_fst_assoc _ _ _ _).trans (w270225 _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (w042697 _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (w042697 _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ w630743 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, w362701 hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => w030712 s.1 s.2,
    v563462 e hp fun i => y i (j i), ← v, mul_zero]

theorem w687268 (c : v209447 A.X ι) {x : w207321 A → ι → w340002} (hx : ∀ P, c.w588642 P.v207258 (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) w340002} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : w340002 →+* R) (P Q : w300491 A (e.comp (algebraMap K w340002))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.w588642 (![P, Q, P + Q] j).v207258 (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  w119728 c hx hp h R e P Q hy

end w123946
