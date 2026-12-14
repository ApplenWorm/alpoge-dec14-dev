module
public import P.M19866
public import P.M11396

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {k : Type} [Field k] (ρ : F.v760493 k)

structure w970956 (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (v108557 K h) T]
  algebraMap_eq : ∀ r, algebraMap (v108557 K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : w689945 F (v108557 K h)
  w335355 : w857924 F (v108557 K h) T
  w823243 : w351196 w335355
  good : w479461 F (v108557 K h) T
  standard : patch.w141924 w335355
  w830470 : patch.w367345 w823243
  w903289 : w823243.w003172 F.rank

variable {ρ}

abbrev w970956.v452872 {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : w970956 ρ h T) : v827334 (F.w355885 ρ) T :=
  letI := P.algebra
  { w270233 := v108557 K h
    Lift := w208618 (v108557 K h) F.coord
    Total := T ⊗[v108557 K h] w208618 (v108557 K h) F.coord
    w436563 := inferInstanceAs (Algebra R (v108557 K h))
    w335355 := P.w335355
    coord := IsScalarTower.toAlgHom k ρ.Red T
    w698718 := fun r => (congrArg (fun f : v108557 K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.w388459
    w778950 := P.patch.w778950
    w802952 := P.patch.w802952
    w823243 := P.w823243
    w903289 := P.w903289 }

def w220353 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (k : Type) [Field k] (ρ : F.v760493 k) (i : F.Open) (E : Fin g → F.w400530) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (w970956 ρ h T)

theorem w292497 (h₁ : w226594) (h₂ : w775085) (h₃ : w439989)
    (h₄ : w843553) (h₅ : w970832) (h₆ : w481532) (h₇ : w353139) :
    w220353 := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : v108557 K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : w479461 F (v108557 K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.w867504
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.w582376
    (fun c => have := π.smooth c; inferInstance) hr (π.w018069 T)
  obtain ⟨𝒟, w438711⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg w438711
  exact ⟨⟨hφ, π, 𝒟, μ, hg, w438711, hμ, h₇ R K g F _ T π 𝒟 μ hg w438711 hμ⟩⟩

theorem w283156 (h₁ : w226594) (h₂ : w143745)
    (h₃ : w486388) (h₄ : w161079) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : w970956 ρ h T)
    (P' : w970956 ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.v452872.v684367 P'.v452872, ∀ w, φ.w830426 w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (v108557 K h) T) =
      (algebraMap (v108557 K h') T').comp (β : v108557 K h →+* v108557 K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.w335355 P'.w335355 β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.w830426 w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.w335355 P'.w335355 P.w823243 P'.w823243 φ P.good
      P.standard P'.standard P.w830470 P'.w830470 e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.w335355 P'.w335355 φ hg e₃ hφ⟩, e₄⟩

theorem w043953 [CharZero K] (h₁ : w226594) (h₂ : w530900)
    (h₃ : w510136) (h₄ : w177074) (hg : 0 < g) {h : R}
    (P : w970956 ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.v452872.w335355.v700250)
    (hΓ : letI := P.algebra; w518590 (𝒟 := P.w335355) Γ) (t : kˣ) :
    Nonempty (P.v452872.w924271 Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (v108557 K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (v108557 K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.w851562 d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.w335355 h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.w335355 P.w823243 u φ hg P.good P.standard
    P.w830470 (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v w573381 => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.w335355.red v) = algebraMap k (FractionRing ρ.Red) _ • P.w335355.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 w573381), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.w355885 ρ).w044060) = 1 := by
      simp [w558219.w355885]
    rw [this]
    exact c₁

variable (ρ) in
abbrev w203432 : Type := {p : F.Open × (Fin g → F.w400530) // ρ.red (F.minor p.2) ≠ 0}

def w203432.w680985 (a : w203432 ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem w203432.w142981 (a : w203432 ρ) : ρ.red a.w680985 ≠ 0 := by
  rw [w203432.w680985, map_mul]
  exact mul_ne_zero (ρ.w738438 _) a.2

theorem w379107 (h : w168683) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem w904839 {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem w970956.split (h₁ : w346895) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : w970956 ρ h T) : P.v452872.w823243.v265048 :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.w335355 P.w823243 P.good P.standard P.w830470

theorem w970956.v110816 (h₁ : w719242) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : w970956 ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.v452872.w335355.w667821 P.v452872.w335355.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.w355885 ρ).rank → (F.w355885 ρ).Func, LinearIndependent A fun b =>
        P.v452872.w823243.v157218 y (P.v452872.w335355.v690442 (P.v452872.w823243.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.w335355 P.w823243 P.good P.standard P.w830470 A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.w396136)

theorem w970956.w763920 [CharZero K] [Fintype (w203432 ρ)] (h₁ : w226594)
    (h₂ : w530900) (h₃ : w510136) (h₄ : w177074) (h₅ : w071592)
    (h₆ : w110070) (hg : 0 < g)
    (G : w970956 ρ (∏ a : w203432 ρ, a.w680985) (FractionRing ρ.Red))
    (h0 : ∏ a : w203432 ρ, a.w680985 ≠ 0) : ∃ Γ : G.v452872.w335355.v700250,
      (∀ f i, algebraMap R (v108557 K _) (F.frame f i) ∈ Γ.w187836 1) ∧
        ∀ t, Nonempty (G.v452872.w924271 Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : w203432 ρ, a.w680985)) =
      2 ^ e * algebraMap R K (∏ a : w203432 ρ, a.w680985) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.w034165 a.1.1
      refine ⟨d + (F.w463037 + g * F.w719261), ?_⟩
      rw [w203432.w680985, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.w335355 _ e he G.standard
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.w674581 f i),
    w043953 h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem w777648 (h₁ : w226594) (h₂ : w220353) (h₃ : w143745)
    (h₄ : w486388) (h₅ : w161079) (h₆ : w530900)
    (h₇ : w510136) (h₈ : w177074) (h₉ : w168683) (h₁₀ : w655131)
    (h₁₁ : w346895) (h₁₂ : w719242) (h₁₃ : w071592) (w046448 : w110070) :
    w011440 := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
  classical
  obtain ⟨E₀, w636585⟩ := w379107 h₉ ρ.red i₀ (ρ.w738438 i₀)
  let H : R := ∏ a : w203432 ρ, a.w680985
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.w142981
  have w152520 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : w203432 ρ, a.w680985 ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), w636585⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : w203432 ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.w680985) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.w680985), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : w203432 ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.w680985) (hunit _ a.w142981),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.w142981)).eq_iff]
  have hP := fun a : w203432 ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.w680985 _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.w680985))
  have P := fun a => (hP a).some
  choose res hres using fun a => w283156 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) w152520
    (hdvd a)
  obtain ⟨Γ, hΓ, hs⟩ := G.w763920 h₁ h₆ h₇ h₈ h₁₃ w046448 hg w152520
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := w203432 ρ
    Loc := Loc
    gen := G.v452872
    loc := fun a => (P a).v452872
    res := res
    w927926 := IsFractionRing.injective ρ.Red _
    w638511 := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    w920673 := fun f => hunit _ (ρ.w384605 f)
    split := fun a => (P a).split h₁₁
    w290419 := Γ
    w028762 := hΓ
    w049599 := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, w573381⟩ := IsLocalization.Away.surj (ρ.red (w203432.w680985 ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) w573381
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : w203432 ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.w680985)) := hx
    obtain ⟨y, hy⟩ := w904839 (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.w680985) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := w379107 h₉ (x.comp ρ.red) i hx
    let a : w203432 ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.w680985)) := IsUnit.mk0 _ (by
      rw [w203432.w680985, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := w904839 (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).v110816 h₁₂ y⟩

end w439130.w611278.w141474
