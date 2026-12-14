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

theorem v475459 (A : W.w706838 H N) (P : W.w022746 N v) (w278648 : w877933) (w798643 : w805170) (w619158 : w942839) (w841737 : w594407) (w409117 : w008826) (fib : w811979) (new : w146940) (w058604 : w516009)
    (w700363 : w315808) {𝒢} (ok : W.w369261 N 𝒢) (h' : v753664 b δ' ι') (hα : w940399 D D d α) (w396367 : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.w662836 x' (v159054 α y) E) : ∃ a ∈ W.v117384 v M, ∃ x η c, (∃ E, a.w662836 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have w583643 := P.w236842 d α⁻¹ _ (w991288 hα) (b.fr _ _ _ t).1
  rw [← w354353, w840396 hα, w221738] at w583643
  obtain ⟨n1, w570428, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y w583643
  obtain ⟨S, w797567, cs, le⟩ := ((w409117 _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.w797567.w955998.1.2 _).trans w396367)
  have t' := w373776 h' t
  have pl : ∀ a : W.S δ'.j, W.w820043 y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.v163401 δ'.w797567.le a)
  obtain ⟨ε, w394478⟩ := w051149 v fun s u => (w529505 m).1 (w298009 w797567.w955998 (w138496 A (A.v157470 t₀)) (le.trans (w768119 (sup_le (sup_le (w523370 t₀)
    fun _ ⟨a, u, e⟩ => (w529505 m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (w952089 A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, w368920, is, e₀⟩ := w676138 w841737 ok (ε.comp (inclusion w797567.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := w570428 M j S w797567 ε y R₀ φ g x₀ cp w394478 w368920 is e₀
  obtain ⟨Q, _, η, η', ζ, w779923, cm, rfl, e, -⟩ := w798643 _ Q₀ _ δ₀.w779923.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (w355704 A w278648 δ') inferInstance (w786214 v) w232663 (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).v584265 (pl a)))
  obtain ⟨δ₁, w097175, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η w779923 ζ t₁) M' R' δ').2 d α η' ζ y hα w396367 cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P w619158 w058604 δ₁
  obtain ⟨x, rfl, o⟩ := on w619158 P h t₂
  obtain ⟨θ, c, k⟩ := w047860 A P w619158 w700363 h h' w097175 e
  exact ⟨a, v509008 h, x, θ, c, o, k⟩

theorem w915672 (w278648 : w877933) (w798643 : w805170) (w619158 : w942839) (w841737 : w594407) (reg : w672629) (w409117 : w008826) (fib : w811979) (new : w146940) (w058604 : w516009) (w700363 : w315808) : w534748 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.v117384 v (3 * M), 𝓕.Finite ∧ ∀ y, w605271 v C y → ∃ a ∈ 𝓕, ∃ x E, a.w662836 x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (w073250 P c).1 (w073250 P c).2
    choose a ι h using fun i => mk A P w619158 w058604 (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => v509008 (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on w619158 P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact v475459 A P w278648 w798643 w619158 w841737 w409117 fib new w058604 w700363 ok h hα dvd_rfl ((w073250 P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact v475459 A P w278648 w798643 w619158 w841737 w409117 fib new w058604 w700363 ok h w150567 (by simpa using u) (w073250 P c).2 (w373776 h t).v509008 ((w221738 y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := w373776 h t
    have t' := w373776 h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, w097175, w626790, w459056, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (w786214 v) w232663 P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (w725699 A (t.v163401 δ.w797567.le) h1) (w725699 A (t'.v163401 δ'.w797567.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (w725699 A (t.v163401 δ.w797567.le) h2) (w725699 A (t'.v163401 δ'.w797567.le) h3)).symm)
    have w079641 : W.S δ'.j ≤ δ₁.S := w459056 ▸ le_sup_right
    have t₁ : δ₁.w588642 ζ y := w300491.v163401 (ε := ((w427383 v ζ).comp δ₁.lam).comp (inclusion w459056.ge)) (w300491.v479243 (fun r => by
      obtain ⟨u, w⟩ := w097175.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.w820043 y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.w540514 _))))).mp this) fun r => by
      have := t'.v163401 δ'.w797567.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.w820043 y r (ζ z : ℂ)) (cm r ⟨r.1, w079641 r.2⟩ rfl)).mp this) w459056.le
    obtain ⟨δ₂, w524794, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y w150567 (by simp) ⟨A.w675509.le.trans w079641, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, w086039] at this
      exact this.imp (sup_le δ₁.w797567.le w079641 ·) (sup_le δ₁.w797567.le w079641 ·)⟩ (fun r r' u => cm r r' ((A.w540514 _).symm.trans u)) t₁
      (by rw [w221738, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P w619158 w058604 δ₂
    obtain ⟨z, rfl, o⟩ := on w619158 P h₂ t₂
    obtain ⟨θ, g, w456038, w475049⟩ := w047860 A P w619158 w700363 h₂ h (k _ _ δ _ _ w097175) e
    obtain ⟨θ', g', w303567, w824431⟩ := w047860 A P w619158 w700363 h₂ h' w524794 e'
    exact ⟨c, v509008 h₂, θ, θ', g, g', z, w475049, w824431, w456038, w303567, o⟩

end w581521.w167885.v458626
