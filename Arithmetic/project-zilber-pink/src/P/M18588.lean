import P.M11771
import P.M89152

set_option autoImplicit false
noncomputable section
namespace w174642.w370419
open Matrix Complex v805736 v805736.w693728 w174642.B
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

theorem w372761 (l1 : v804937) : w969954 := by
  intro w088230 main bas pt w069986 w676138 nu w067916 w790521 w152994 n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨w922911, w012489, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, w747348, t1, d1, w583709⟩ := w676138 g n m L J₀ c h
  replace w583709 : ∀ τ x, c.w878349 τ x → w012146 L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * w825663 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * w825663 L ℂ * of (B c.τ₀) ∧ ∀ F, w012146 L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (w293545 L J₀)) (Fin (w293545 L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := w583709
  obtain ⟨s1, s2, w624511⟩ := w152994 g n m L J₀ c h
  choose! φ hφ using w069986 g n m L J₀ c h
  have w109143 := fun γ : Γ => ar.1 γ.1 γ.2
  have w145165 : ∀ {τ τ' x}, c.w878349 τ x → c.w878349 τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have w367532 : ∀ {τ x x'}, c.w878349 τ x → c.w878349 τ x' → x = x' := fun a b => w785766 c (a.2.symm.trans b.2)
  have w396367 : ∀ {τ x} {u : Matrix (Fin (w293545 L J₀)) (Fin (w293545 L J₀)) ℂ}, c.w878349 τ x → ∀ F : w196953 L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (w583709 τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ w120596 (w583709 τ x o).1 hu)
      exact ⟨a, by rw [v3, v193183 (w583709 τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, w499379⟩ : ∃ (a : Γ → w300491 g → w300491 g) (j : Γ → w300491 g → ℂ), c.w696799 a ∧
      (∀ γ, ∀ τ ∈ v232593 c.v674267, ∃ u : Matrix (Fin (w293545 L J₀)) (Fin (w293545 L J₀)) ℂ, u.det ≠ 0 ∧
        w656176 ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, w750543 (v232593 c.v674267) (j γ) ∧ ∀ p q, w750543 (v232593 c.v674267) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.w878349 τ x → _ := fun γ τ x o => (w583709 _ _ (hφ _ (w677642 (w109143 γ) (w583709 τ x o).1).1)).2.2 _
      (w677642 (w109143 γ) (w583709 τ x o).1)
    refine ⟨fun γ τ => of (T (w656176 ℂ γ.1 * of (B τ) :)), fun γ τ => d (w656176 ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (w677642 (w109143 γ) (w583709 τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, w780697, w991243⟩ := k γ τ x o
      exact ⟨u, u1, w780697.trans (congrArg (fun s => of (B s) * u) e.symm), w991243⟩
    have w674330 : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((w656176 ℂ γ.1 * of (B (of τ)) :) : w196953 L J₀))
        {τ | of τ ∈ v232593 c.v674267} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (w747348 r q) (w656176 ℂ γ.1 p r)
    have w399631 : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((w656176 ℂ γ.1 * of (B (of τ)) :) : w196953 L J₀))
        {τ | of τ ∈ v232593 c.v674267} {F | ∃ x, w012146 L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, w677642 (w109143 γ) (w583709 _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp w674330 w399631, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp w674330 w399631) p) q⟩
  have w382730 : ∀ (γ : Γ), ∀ x ∈ v202846 L J₀, w581521.v089970 γ.1 x ∈ v202846 L J₀ ∧ φ (w581521.v089970 γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(w109143 γ).2.subset ⟨x, hx, rfl⟩, w145165 (hφ _ ((w109143 γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : w704127 c.v674267 a j fun τ => ‖((of (B τ))ᴴ * w825663 L ℂ * of (B τ)).det‖ := by
    refine ⟨w922911.2.1, ⟨_, w012489.1⟩, fun τ hτ => ?_, w499379, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(w583709 τ x o).1, (w583709 τ x o).2.1⟩, (w067916 g n m L J₀ c h Γ a ar.1 ha).2,
      (w067916 g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨w145165 (ha 1 τ x o) ((show w581521.v089970 1 x = x from (congrArg (· *ᵥ x) w533388).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := w145165 (ha _ τ x o) ((show w581521.v089970 (δ.1 * γ.1) x = w581521.v089970 δ.1 (w581521.v089970 γ.1 x) from
        (congrArg (· *ᵥ x) (w283727 δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, w780697, w991243⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, w187560, w850106⟩ := hj (δ * γ) τ hτ
      rw [show w656176 ℂ (δ * γ).1 = _ from w283727 δ.1 γ.1, Matrix.mul_assoc, w780697, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at w187560
      exact ⟨e, by rw [w850106, w991243, v3, ← v193183 (w583709 _ _ (ha _ τ x o)).1.2.2 w187560, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := w624511 γ.1 (w109143 γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, w780697, w991243⟩ := hj γ τ hτ
      rw [w991243, ← v376252, ← w780697, w896533 (w109143 γ)]
  have w283547 : ∀ {k f}, w581521.w232148 L J₀ Γ k f → ∀ x ∈ v202846 L J₀, f (B (φ x)) = 0 ↔ ∀ F, w012146 L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (w583709 _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (w583709 _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (w583709 _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, w581521.w232148 L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : w581521.v556251 L J₀ Γ = v556251 (v202846 L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (w283547 y x hx).symm).trans (Set.forall_mem_image (f := fun (f : w196953 L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, w581521.w232148 L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (w283547 y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (w283547 y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.v674267 → (∀ τ x, c.w878349 τ x → (τ ∈ v232593 𝔨 ↔ x ∈ w581521.v232593 L J₀ U)) →
      ((v232593 𝔨).Nonempty ↔ (w581521.v232593 L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ w581521.v232593 L J₀ U, x = w581521.v089970 γ y} =
        v202846 L J₀ ∩ φ ⁻¹' v609327 a ⊤ (v232593 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ v232593 𝔨, ∃ y ∈ w581521.v232593 L J₀ U, c.w878349 τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(w382730 ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (w382730 ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, w223984, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, w223984, w367532 (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := v805736.w305071.w248306 _ _ (v202846 L J₀) (v232593 c.v674267) φ 𝓕
    (w746268 c.v674267 a j (fun τ => ‖((of (B τ))ᴴ * w825663 L ℂ * of (B τ)).det‖) ⊤) (w581521.w733592 L J₀ Γ) (w733592 c.v674267 a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = w581521.v089970 γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, w145165 (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => w747348 p q) fun τ u => (pt _ u).imp fun x o => (w583709 _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (w583709 τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (w583709 _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (w583709 τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, w207706⟩
      have fr : ∀ x F, w012146 L J₀ x F → _ := fun x F u => (w583709 _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((w088230 g _ _ w922911).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ v232593 c.v674267 from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, w247127, w187560, w850106⟩ := fr x F u
        obtain ⟨w223984, y2⟩ := w396367 (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero w247127 v1)
          ((congrArg (· * v) w187560).trans (Matrix.mul_assoc _ _ _))
        rw [w223984, y2, e, w850106, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, w247127, w187560, w850106⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨w223984, y2⟩ := w396367 (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (w656176 ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 w247127)
          ((congrArg (w656176 ℂ γ * ·) w187560).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [w223984, y2, e, w850106, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, w247127, w187560, w850106⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (w207706 _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 w247127
        rw [e, w850106, w187560, v376252, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨w223984, y2⟩ := w396367 (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [w223984, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, w456038, w475049, e⟩, e'⟩ => (s2 𝔨 w456038 w475049).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U w456038 u.2).1.1 w475049, (e'.trans (by rw [e])).trans (sp 𝔨 U w456038 u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(w382730 ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (w382730 ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, w367532 (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (w790521 g n m L J₀ c h Γ a ar ha) _ w012489.1)
  rw [← hd] at z
  unfold w581521.v006856 w581521.w912452 w581521.w018698 w581521.w061664 w581521.w316019 w581521.dim w581521.v043199 w581521.w989219
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show v954721 (fun p q => ∃ γ ∈ Γ, q = w581521.v089970 γ p) {x} = {q | ∃ γ ∈ Γ, q = w581521.v089970 γ x} from
    Set.ext fun _ => exists_eq_left] at this

end w174642.w370419
