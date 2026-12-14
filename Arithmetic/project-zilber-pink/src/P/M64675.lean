import P.M62124

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w675311
open Matrix Complex w581521 w581521.L w175273.S
open w810138 (w613553 w238469 v460876 w040329 v886128 w467740 w143928)
open w228282 (w694113 v918804 w419489 v879467)
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)

theorem v738330 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem w151568 {N : ℕ} {γ γ' : w473129 n} (h : w656176 (ZMod N) γ = w656176 (ZMod N) γ') : w217210 N (γ⁻¹ * γ').1 1 := fun i j => by
  have := w283727 (R := ZMod N) γ⁻¹ γ'
  rw [← h, (w619373 γ).2, ← w533388] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem w199624 {γ γ' : w473129 n} (h : w323984 D μ₀ (γ.1.map Int.cast)) (h' : w323984 D μ₀ (γ'.1.map Int.cast)) :
    w323984 D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := w619373 (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from w283727 γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (w954675.v308409 h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : w427199 n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (w656176 ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def w915440 (M : ℕ) : Subgroup (w473129 n) where
  carrier := {γ | ∃ β ∈ w228282.w457624 g r M, ∃ δ ∈ B.D.w499190 M, v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [w119666, show w430843 _ = _ from w283727 _ _, show w430843 _ = _ from w283727 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [w241829, show w430843 _ = _ from w533388, show w430843 _ = _ from w533388]; exact w839619 e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.v308409 (w798973 β).2 (w002485 δ).2 (w002485 _).1⟩
variable (a : w481439) (h₀ : μ₀ ∈ w715738 D)
include a
theorem w784069 (m : μ ∈ v202846 D μ₀) {z} : z ∈ w892357.v460018 (w228282.v482476 g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)), μ + s ∈ v202846 D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := w023841 e m
  have k : ∀ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)), w246276 ℂ e.α *ᵥ (I • (μ + s)) = v337716 (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, v150566 e (w205928 o), add_zero]
  constructor
  · rintro ⟨⟨w617143, w020316⟩, -, w209388⟩
    obtain ⟨s, o, hs⟩ := (w600655 e).le w020316
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have w574720 : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.v687841 z - B.v687841 (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) w209388
      simpa [w892357.v687841, w234091.v780494, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (w079735 e).2 ⟨⟨w617143, w574720 ▸ x.2⟩, by rw [k _ o, w574720], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := w023841 e m'
    have w : (e.σ (μ + s)).1 ∈ w228282.v460018 (w228282.v482476 g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (w600655 e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.w556812 g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.w419095.1).2.2.2.subset w
    refine ⟨w, (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [w892357.v687841, w892357.v687841, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show v918804 (e.σ (μ + s)).1 = v918804 (e.σ μ).1 by rw [hS]; ext; simp [v918804, w228282.v394629], sub_self]
    exact zero_mem _
theorem v453658 (x : w037870) : w993993 := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine w583910 (w258983 (a.b.w043067 g) (v467982 e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.w860498 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ w228282.w457624 g r M → w419489 β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, ∀ β ∈ w228282.w457624 g r M, ∀ δ ∈ B.D.w499190 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.w602365 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := w439204 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.w602365 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, e.σ μ' ∈ w892357.w059429 M {e.σ μ} ↔ ∃ γ ∈ w915440 e M, μ' = w246276 ℂ (w430843 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.w051665 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.w586532 _).1]
        rw [← ((a.l.w751528 g r _ (w023841 e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (w798973 β).2, ((a.G.f.w586532 _).2.2.1 _).1])
        (by simp only [w, v089970]; rw [mulVec_mulVec, (w619373 δ).2, one_mulVec]))
      have := R.mul R'
      rw [(w798973 β).1, (w002485 δ).1] at this
      obtain ⟨γ, rfl⟩ := w950700 i i' this.v122109
      have v := R.w754151 a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, w886067 e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.w754151 a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨w915440 e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.v905798 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := v738330 (Q := fun γ => ∃ (β : w467740 (g + r)) (δ : w473129 B.D.n), w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧
      v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)) (fun γ _ => w656176 (ZMod N) γ) fun γ i γ' i' h => l _ (w199624 i i') (by simpa using w199624 i' i) (w151568 h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 w042049 using fun (γ : w473129 n) (h : ∃ (β : w467740 (g + r)) (δ : w473129 B.D.n), w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧
      v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := v738330 (Q := (· ∈ w915440 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), w656176 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, w151568 (congrArg Prod.snd h)⟩, by
        rw [w119666, show w430843 _ = _ from w283727 _ _, show w430843 _ = _ from w283727 _ _]
        exact ((w042049 γ i).v308409 (w798973 _).2 (w002485 _).2 (w002485 _).1).mul (w042049 γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [w738304]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [w611040, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      w611040, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (w784069 e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, w198504 e a m h₀ (w205928 o), ← w738304]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, w198504 e a m h₀ (w205928 o), ← w738304] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.w754151 a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← w675402, (w002485 γ).2, w568596, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (w784069 e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end w175273.w675311
