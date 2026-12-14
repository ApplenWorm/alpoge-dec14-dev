import P.M81382

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.v458626
open Matrix MvPolynomial NumberField w581521.w933418 w128585 IsLocalRing
open Subring (inclusion)
open w704916 (v463352 w915899)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {l N : ℕ} {H : w692049.w555103 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : v921748 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.w704127 v M R} {δ' : W.w704127 v M' R'} {a : w289150 v C s M} {b : w289150 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : w295602 D.n ℝ} {α : w427199 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem w421220 (w619158 : w942839) (P : W.w022746 N v) (h : v753664 a δ ι) : ∃ x y E, a.w662836 x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on w619158 P h t; ⟨x, y, E, u⟩
theorem w000942 (A : W.w706838 H N) (h : v753664 a δ ι) {x} (t : a.w662836 x y E) : ∃ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (w300491.v163401 u δ.w797567.le)).2.1 _ (w704916.w481330 δ.iso (w427383 v (x.comp ι)))).2
theorem v105279 (A : W.w706838 H N) (P : W.w022746 N v) (w551451 : w982116) (w058604 : w516009) (w700363 : w315808) (h : v753664 a δ ι) : ∃ c ∈ W.v117384 v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.w704127 v M' R) b ι' (e : a.R →+* w289150.R b), v753664 b δ' ι' → δ'.w943200 δ (.id R) → e.comp ι = ι' → w694117 b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (w551451 _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := w058604 _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, v509008 h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine w118672 A P w700363 h' h₃ (w009972 := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.w820043 y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem v452230 (w619158 : w942839) (w918455 : w136927) (pt : v441779) (w043961 : w749992) (w551451 : w982116) (w058604 : w516009) (w700363 : w315808) : v739701 := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := w551451 _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => w860715 h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.w779923.2.2
    exact ⟨(RingEquiv.ofBijective _ ((w619158 p _ R _ hp.out δ.w779923).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, w421220 w619158 P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := v105279 A P w551451 w058604 w700363 h
    exact ⟨δ.w797567.w955998.1.2.imp fun M' e => ⟨e, δ.w073250.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ w989465 u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', w942729, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (w685942 f e) m₀
    obtain ⟨b, j', h'⟩ := w058604 _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := v105279 A P w551451 w058604 w700363 h'
    exact ⟨b, v509008 h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h w942729 (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => w860715 h'
        (k' _ _ y y' u (w373776 h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := w000942 A h t
    obtain ⟨k', m', rfl⟩ := w000942 A h' t'
    obtain ⟨g, u, e⟩ := w790433 m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ w265582 r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : w427199 s.N T) (z : T →+* v.V), g.map (w427383 v (σ'.comp z)) = (g.map (w427383 v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (w043961 _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (v062926 A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (w685942 f e)) hk m m₁ w265582).2.2.2 _ _ k
      (δ.w797567.le.trans (w373776 h t).le) (δ'.w797567.le.trans (w373776 h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have w628036 : ∀ x y, (∃ E, c.w662836 x y E) → δ.w588642 ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact w373776 h (w221738 y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := w421220 w619158 P h'
    obtain ⟨σ, w685942, e⟩ := (w918455 p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.w779923 (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : w340002), b.1 = algebraMap _ _ q → W.w300491 y₀ ((w427383 v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (w328655 hb μ)).trans (congrArg σ ((u b).v584265 (hb ▸ A.w688498 u.v509008 q)))
    have t := w373776 h t
    obtain ⟨y₁, w206125, u, mk, cg⟩ := (δ.w797567.w609940 σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (w628036 _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).v584265 (A.w688498 t.v509008 q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((w427383 v (x.comp ι')).comp δ'.lam) δ'.w797567).1 fun b q hb =>
      have := (δ'.w797567.w609940 σ).2 (.inr w685942) _ b.2 _ _ _ q mk cg (hb ▸ A.w688498 (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (w373776 h' t₀)).trans (this.v584265 (hb ▸ A.w688498 this.1 q))
    exact w860715 h' (((pt _ _ _ δ'.w797567).2 _ _ t').2 (((pt _ _ _ δ.w797567).2 _ _ (w628036 x y' (w860715 h' t'))).1 t))

end w581521.w167885.v458626
