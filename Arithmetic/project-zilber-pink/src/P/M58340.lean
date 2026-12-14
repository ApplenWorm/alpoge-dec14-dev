import P.M19359
import P.M11610
import P.M84995

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (w467740 g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

def w692578 (H : v405338) : Prop := ∀ g n M c 𝒯, w767388 g M c 𝒯 → ∀ (D : v974137 g (n + 1) M (w087680 n)) (Γ : Subgroup (w467740 g)),
  ∀ h ∈ D.w357546, ∃ f ∈ w702185 Γ n, ∀ p ∈ v003294 g n, f p = 0 ↔ ∃ γ ∈ w517287 H Γ n, h (v458770 (w026888 γ p)) = 0

variable (H : v405338) {γ : w467740 (g + (n + 1))} {p q : w167165 g n}
include H
theorem w992061 {r : ℕ} (w841755 : w521616 g r M 𝒯) {γ : w467740 (g + r)} (a : w419489 γ) {Z : Set (w300491 (g + r))} (w512847 : Z ⊆ w982834 g r) :
    w059429 (w457624 g r M) (v089970 γ.1 '' Z) = v089970 γ.1 '' w059429 (w457624 g r M) Z := by
  obtain ⟨S, nm⟩ := w841755.fin
  have w530770 := fun δ h => ((w841755.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (w419489.v308409 a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.w939312 (w530770 _ k) a (w512847 hz), ← H.w939312 a (w530770 δ h) (w512847 hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.w939312 a (w530770 _ k) (w512847 hz), ← H.w939312 (w530770 δ h) a (w512847 hz), inv_mul_cancel_right]

variable (w177911 : w752158)
include w177911
theorem w543404 {f : w167165 g n → ℂ} (hf : f ∈ w702185 Γ n) (a : γ ∈ w517287 H Γ n) (h : p ∈ v003294 g n) (z : f p = 0) :
    f (w026888 γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := w054145 w177911 h
  obtain ⟨γ₀, b, l, x, d⟩ := w784683 H a
  rw [w264106 H d hτ]
  have e : ∀ α ∈ s, w957165 m (u α) (v089970 γ₀.1 τ) (toR (v886128 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * w957165 m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, w630743, w367541, -⟩ := ((w177911 g).2 Γ k m (u α)).1 (hu α hα)
      exact (w367541 _ (w047994.w893910 H.w079641 γ₀ hτ) _ l).trans (congrArg _ (w630743 γ₀ b τ hτ v))
  simp only [w957165] at e z ⊢
  generalize (toR (v886128 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : w221971 (-(m * v703851 (v089970 γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (w221971 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (v886128 γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * w221971 (-(m * v703851 τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (w743280 : w008834) (w841755 : w521616 g (n + 1) M 𝒯) (D : v974137 g (n + 1) M (w087680 n))
include w743280 w841755
theorem w147086 {Y : Set (w167165 g n)} (hY : Y ⊆ v003294 g n) : up (w982834 g (n + 1)) D.θ v458770 Y =
    w059429 (w457624 g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = v458770 p + v276023 g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (w511466 H w743280 D (w276972 H w177911 (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (w276972 H w177911 (hY hp)).1
    have m' := H.w688049 ((w841755.mem δ).1 a).1 (w192593 H m t)
    exact ⟨m', p, hp, (w511466 H w743280 D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem w552100 (a : γ ∈ w517287 H Γ n) {Y : Set (w167165 g n)} (hY : Y ⊆ v003294 g n) :
    up (w982834 g (n + 1)) D.θ v458770 (w026888 γ '' Y) = v089970 γ.1 '' up (w982834 g (n + 1)) D.θ v458770 Y := by
  rw [w147086 H w177911 w743280 w841755 D hY, w147086 H w177911 w743280 w841755 D (by rintro _ ⟨p, hp, rfl⟩; exact (w718370 H w177911 a (hY hp)).1),
    ← w992061 H w841755 a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact w192593 H (w276972 H w177911 (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, v458770 (w026888 γ p) + v276023 g n t = v089970 γ.1 (v458770 p + v276023 g n (u + t)) := fun p hp => by
    have m := (w276972 H w177911 (hY hp)).1
    exact (w718370 H w177911 a (hY hp)).2.imp fun u e t => by rw [e, ← w889794 H a.1.1 (w192593 H m u), w435194 H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem w850874 (w747348 : w971503) (hΓ : ∀ γ₀ : w467740 g, w217070 (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ v003294 g n) (hq : q ∈ v003294 g n)
    (h : w478944 (D.θ (v458770 p)) (D.θ (v458770 q))) : ∃ γ ∈ w517287 H Γ n, q = w026888 γ p := by
  obtain ⟨δ, a, t, e⟩ := (w511466 H w743280 D (w276972 H w177911 hp).1 (w276972 H w177911 hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := w054145 w177911 hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := w054145 w177911 hq
  obtain ⟨w530770, pr⟩ := (w841755.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.v989340 w530770
  rw [w120287, w120287, v276023, ← H.w931863 hτ _ (w332747 y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.v509008 hτ (w321856 n v) (w332747 y (v703851 τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (w841755.off _ (H.v509008 hτ' (w321856 n v') (w332747 y' (v703851 τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← w707562 H w747348 hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, w707562 H w747348 hτ v hy, smul_mul_assoc])
  rw [H.w672237 hτ _ (w332747 y' _) d] at e
  have w419095 := (w332747 y' (v703851 τ v + t)).add (w601038 (H.w247196 (v886128 γ₀.1) (w519884 b) d.w419095 (w321856 n v)))
  have e1 := congrArg v918804 e
  have e2 := congrArg w340883 e
  rw [H.w405555 hτ' _ (w332747 y' _), H.w405555 (w047994.w893910 H.w079641 γ₀ hτ) _ w419095] at e1
  rw [H.w760713 hτ' _ (w332747 y' _), H.w760713 (w047994.w893910 H.w079641 γ₀ hτ) _ w419095, w217337] at e2
  obtain ⟨γ, u, w⟩ := w976467 (n := n) H (hΓ γ₀ (H.w603103 d ▸ (w841755.w602365 δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [w264106 H w hτ, e1, show v' = toR (v886128 γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [w321856, w343542, w519884] using congrFun (congrFun e2 i) 0]

omit w841755 in
theorem w981721 (w085608 : w952054) (w399601 : w573018) (tr : w925875) (w747348 : w971503) (go : w101002) (hb : w701186) (mu' : w559053) (w914363 : w665054) (al : w289549)
    (w959335 : w588623) (w892377 : w513363) (f2 : w692578 H) : w254435 := by
  rintro z g n Γ ⟨N, w314287, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).v873474 (mu' g)).v873474 (al g)).v873474 (z g)
  have w269440 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ w314287) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (w087680 n) w006807
  have w841755 := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, w293545⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, w490815⟩ := w892377 g n M c 𝒯 G D
  have w942729 := fun p (h : p ∈ v003294 g n) => (w276972 H w177911 h).1
  have w302158 := fun p (a : p ∈ v003294 g n) q (b : q ∈ v003294 g n) =>
    w850874 (Γ := Γ) H w177911 w743280 w841755 D w747348 (fun γ₀ h => hN γ₀ (w047994.w628060 (w269440.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ v003294 g n, ∀ Y' ⊆ v003294 g n, up (w982834 g (n + 1)) D.θ v458770 Y = up (w982834 g (n + 1)) D.θ v458770 Y' →
      v954721 (w842419 Γ) Y ⊆ v954721 (w842419 Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (w829228 H w177911 (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨w942729 p (a hp), p, hp, w906773 _⟩
    obtain ⟨δ, y, rfl⟩ := w302158 p' (b hp') p (a hp) k
    exact ⟨p', hp', (w829228 H w177911 (b hp')).2 ⟨_, mul_mem x y, (w419227 H w177911 y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, w996675 𝔥 B v₀ L w₀ ⊆ v003294 g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine fin w085608.w398042 w085608.w146935 w085608.w177008 w085608.w816270 tr (a := w026888) (Γ := w517287 H Γ n) (σ := v458770) (θ := D.θ)
    (w085608.w602140 _ _ _ _ _ D.model).1 (w085608.w913482 _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    w942729 ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [w026888, w047994.v834731 H.w079641, (w276972 H w177911 a).2], fun γ b => ⟨(w718370 H w177911 b a).1,
      fun δ d => w419227 H w177911 b d a⟩⟩) (fun p a q => w829228 H w177911 a) (fun γ a W cl => ?_) ?_ w302158
    (fun f hf => ⟨w811960 H w085608.w075484 w743280 w747348 w959335 w914363 w177911 G w841755 D w314287 hN w269440 hf, fun γ a p b => w543404 H w177911 hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ v003294 g n ∧ D.w060384 (up (w982834 g (n + 1)) D.θ v458770 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := w293545 𝔥 T v1 v2
    rw [show Module.finrank ℚ (w087680 n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, w490815, ← v3] at this
    exact Nat.succ_injective this
  · have k : F.v556251 (w982834 g (n + 1)) D.w357546 {T ∈ w982834 g (n + 1) | v089970 γ.1 T ∈ W} :=
      w185545 (fun _ h => h.1) fun T t w408590 => by
        obtain ⟨f', x, y, w⟩ := w756166 cl (H.w688049 a.1.1 t) fun c => w408590 ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((w914363 g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert v105279 w942729 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := w718370 H w177911 a hp
    have m := H.w688049 a.1.1 (w942729 p hp)
    exact (w418514 cl m (w942729 _ x) ((w511466 H w743280 D m (w942729 _ x)).2 ⟨1, one_mem _, t, by
      rw [w047994.v834731 H.w079641, e, w889794 H a.1.1 (w942729 p hp)]⟩)).trans (and_iff_right (w942729 p hp)).symm
  · obtain ⟨S, nm⟩ := w841755.fin
    obtain ⟨S', x, y⟩ := w884984 (Γ := w517287 H Γ n) (Γ₁ := w457624 g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := w718370 H w177911 (mul_mem (inv_mem h.2.1) a) hp
    exact (w511466 H w743280 D (w942729 p hp) (w942729 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (w718370 H w177911 x (hY hp)).1, ?_⟩⟩
    have w837989 := ((H.w066881 g _).2.2.1 γ x.1.1).1
    obtain ⟨w395336, j⟩ := w556393.w922011 (w556393.w315547 w837989) 𝔨
    obtain ⟨-, w456038, -, w475049⟩ := w399601 g _ _ w837989
    obtain ⟨-, w303567, w824431, -⟩ := (w475049 𝔨 w395336 j).2.2 T' a.1
    refine ⟨w395336, _, w303567 a, (w556393.w907795 (w556393.w315547 w837989) (w456038 _) j).1 b, ?_⟩
    rw [w552100 H w177911 w743280 w841755 D x hY, e, ← w992061 H w841755 x.1.1 fun _ h => h.1, ← w824431,
      show v089970 γ.1 = w913766 (v886128 γ.1) from funext (w411693 _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨w996675 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (w982834 g (n + 1)) D.θ v458770 Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := v467137 w942729 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end w228282.v542856
