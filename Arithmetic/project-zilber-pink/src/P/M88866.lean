import P.M99213
import P.M51106

set_option autoImplicit false
noncomputable section
namespace w175273.C
open Matrix Complex
open w581521 (w148367 ad w825663 v337716 v089970)
open w581521.L (w954675 w084195 w611040 w656176 w619373 w924887)
variable {n : ℕ} {L : w148367 n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure w387038 {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, v869863 L J₀ J B}
  wt : ∀ J B, v869863 L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, v869863 L J₀ J B → f (w656176 ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, v869863 L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * w825663 L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def v208596 (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), w387038 L J₀ Γ k f ∧
  ∀ J ∈ w581521.v202846 L J₀, F J = 0 ↔ ∀ B, v869863 L J₀ J B → f B = 0}

theorem w185112 : w581521.v556251 L J₀ Γ = w228282.v556251 (w581521.v202846 L J₀) (v208596 L J₀ Γ (w581521.w293545 L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, v869863 L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, v869863 L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, w581521.w232148 L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ w581521.v202846 L J₀, F J = 0 ↔ ∀ B, v869863 L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem w939683 {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem v498322 (μ₀ : Fin n → ℂ) (f : w196953 (w698385 L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ w779923 L 0 ℂ 2) (B : w196953 (w698385 L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = w228282.w221971 (v508012 ℂ 0 ⬝ᵥ s) * f B := by
  rw [w230021 two_ne_zero hs, w611040, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, w228282.w221971, mul_zero, exp_zero, one_mul]
  rfl

theorem w166609 {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → w196953 (w698385 L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, w232148 (w698385 L) μ₀ Γ k χ (f χ)) : w232148 (w698385 L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := v498322 μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem w276365 (h : J₀ ∈ w581521.w715738 L) {d : ℕ} (hd : d = w581521.w293545 L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : w387038 L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : v869863 L J₀ J F) : (∀ B, v869863 L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, w780697⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) w780697).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem w062741 (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = w656176 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ w581521.w715738 L) (ar : ∀ γ ∈ Γ, w581521.w323984 L J₀ γ) {f : w196953 (w698385 L) (w353116 J₀) → ℂ} (m : w387038 L J₀ Γ k f) :
    w232148 (w698385 L) (w353116 J₀) Γ k 0 fun B => f fun i j => ((w825663 L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (w293545 (w698385 L) (w353116 J₀))) ℂ, (w825663 L ℂ)⁻¹ * (w825663 L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (w084195 (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (w939683 _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => v498322 _ (fun B => f fun i j => ((w825663 L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := w136555 h b
    exact ⟨J, show v869863 L J₀ J ((w825663 L ℂ)⁻¹ * (w825663 L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := w136555 h b
  · show f ((w825663 L ℂ)⁻¹ * (w825663 L ℂ * of F * g) :) * _ = f ((w825663 L ℂ)⁻¹ * (w825663 L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := w677642 h ((w601206 h).2 (ar γ g)) p
    rw [w062741] at e1 e2
    show f ((w825663 L ℂ)⁻¹ * ((w656176 ℂ γ)ᵀ * (w825663 L ℂ * of F)) :) = f ((w825663 L ℂ)⁻¹ * (w825663 L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (w865828 h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * w825663 L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, w694113⟩ := w677642 h u p
    show ‖f ((w825663 L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (w825663 L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, w694113]
    exact q J' F' p'

theorem v105279 (h : J₀ ∈ w581521.w715738 L) (ar : ∀ γ ∈ Γ, w581521.w323984 L J₀ γ) {f : w196953 (w698385 L) (w353116 J₀) → ℂ}
    (m : w232148 (w698385 L) (w353116 J₀) Γ k 0 f) : w387038 L J₀ Γ k fun F => f fun i j => (w825663 L ℂ * of F) i j := by
  refine ⟨m.holo.comp (w939683 _ _) fun F ⟨J, p⟩ => ⟨_, (w670917 h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (w825663 L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((w670917 h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((w670917 h F).2 p))
    show w825663 L ℂ * (w656176 ℂ γ * of F) = (w656176 ℂ γ⁻¹)ᵀ * (w825663 L ℂ * of F)
    conv_lhs => rw [← w924887 (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (w656176 ℂ γ⁻¹), (w619373 γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (w865828 h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((w670917 h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * w825663 L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, w694113⟩ := w677642 h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (w865828 h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, w247127, w187560⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, w187560, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ w247127.isUnit]
    have w617143 : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ w247127.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z w617143
    have y := m.wt _ _ ((w670917 h F').2 p') t w617143
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (w825663 L ℂ * of B₀) :)‖ ≤ C at x
    change f (w825663 L ℂ * of F' * t :) * _ = f (w825663 L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (w825663 L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (w825663 L ℂ * of F :)‖ = N, norm_nonneg (f (w825663 L ℂ * of F :)) = hN at x ⊢
    rw [w694113, z, w174642.w370419.v376252, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem w485950 (U : Set (Fin n → ℚ)) :
    w353116 J ∈ w228282.w534672 ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := v337716 J) ?_⟩
  · rw [← w250200 J, ← one_smul ℂ (w353116 J)]
    generalize w353116 J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [w603763]
    | zero => convert Submodule.zero_mem _; funext i; simp [w603763]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [w603763]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [v337716]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [v337716]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [v337716]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [v337716]

theorem w470265 {J' : Fin n → ℝ} : Eqv (w698385 L) Γ (w353116 J) (w353116 J') ↔ ∃ γ ∈ Γ, J' = v089970 γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ w353116 J = w353116 (v089970 γ J) := fun γ => by
    rw [w611040, add_zero, mul_one, v089970, ← w748874, w062741]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact w207518 (p.trans (e γ))

theorem w743586 : w507409 := fun H n L J₀ Γ h ar => by
  have z := H n (w698385 L) (w353116 J₀) Γ (w783471 L J₀ h) ⟨fun γ g => (w601206 h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((w601206 h).1 g)⟩⟩
  have mp : Set.MapsTo w353116 (w581521.v202846 L J₀) (w175273.v202846 (w698385 L) (w353116 J₀)) := fun J j => (w266337 h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ w581521.v202846 L J₀, v089970 γ J ∈ w581521.v202846 L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have w807418 : ∀ U, v232593 (w698385 L) (w353116 J₀) U = w353116 '' w581521.v232593 L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (w062206 h).le m.1
      exact ⟨J, ⟨j, (w485950 _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (w485950 _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ w581521.v232593 L J₀ U, J = v089970 γ J'} =
      w581521.v202846 L J₀ ∩ w353116 ⁻¹' w228282.v954721 (Eqv (w698385 L) Γ) (v232593 (w698385 L) (w353116 J₀) U) := fun U => Set.ext fun J => by
    rw [w807418]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, w470265.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := w470265.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := w248306 (𝓕 := v208596 L J₀ Γ (w293545 (w698385 L) (w353116 J₀))) (S := w581521.w733592 L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = v089970 γ p)
    (𝓖 := w382262 (w698385 L) (w353116 J₀) Γ) (T := w733592 (w698385 L) (w353116 J₀) Γ) (R' := Eqv (w698385 L) Γ) (w062206 h).symm
    (w633870 mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ w353116, ⟨k, _, v105279 h ar.1 (w166609 fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (w865828 h) j
      exact ⟨fun e B p => (b _ _ ((w670917 h B).2 p)).1 e, fun e => (b _ _ ((w670917 h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (w485342 mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ w603763, ⟨k, {0}, fun _ B => f fun i j => ((w825663 L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := w136555 h p
      rw [Finset.sum_singleton, Function.comp_apply, w250200, b J q.1, w276365 h (w865828 h) a q]
      show _ ↔ f ((w825663 L ℂ)⁻¹ * (w825663 L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (w084195 (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, w250200]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, w807418 U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (w807418 U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, w470265.2 ⟨γ, g, e⟩⟩, fun e => w470265.1 e.2⟩) z
  rw [show Module.finrank ℚ (w698385 L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, w865828 h] at z
  unfold w581521.v006856 w581521.w912452 w581521.w018698 w581521.w061664 w581521.w316019 w581521.dim w581521.v043199 w581521.w989219
  rw [w185112]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show w228282.v954721 (fun p q => ∃ γ ∈ Γ, q = v089970 γ p) {x} = {q | ∃ γ ∈ Γ, q = v089970 γ x} from
    Set.ext fun _ => exists_eq_left] at this
end w175273.C
