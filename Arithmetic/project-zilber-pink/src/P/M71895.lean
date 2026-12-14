import P.M99140
import P.M36713

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial w056784.v542856
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w003125 (H : v405338) (w177911 : w752158) (w743280 : w008834) (w085608 : w952054) (w399601 : w573018) (tr : w925875) (w747348 : w971503) (hb : w701186) (w914363 : w665054) (w959335 : w588623)
    (w892377 : w513363) (f2 : w692578 H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (G : w767388 g M c 𝒯) (w314287 : 0 < N)
    (w269440 : N ∣ M) (D : v974137 g (n + 1) M (w087680 n))
    (sp : F.Spec (w982834 g (n + 1)) D.θ D.w060384 D.v657442 D.w632472 (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (w467740 g)}
    (hN : ∀ γ : w467740 g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : w771876 (v003294 g n) (w982834 g (n + 1)) D.θ v458770 D.w060384
      (w702185 Γ n) (w010729 Γ) (w842419 Γ) {Y | Y ⊆ v003294 g n ∧ D.w060384 (up (w982834 g (n + 1)) D.θ v458770 Y)} := by
  have w841755 := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := w892377 g n M c 𝒯 G D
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
  refine w177024 w085608.w398042 w085608.w177008 tr (R := w842419 Γ) (a := w026888) (Γ := w517287 H Γ n) (σ := v458770) (θ := D.θ)
    (w085608.w602140 _ _ _ _ _ D.model).1 (w085608.w913482 _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    w942729 ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [w026888, w047994.v834731 H.w079641, (w276972 H w177911 a).2], fun γ b => ⟨(w718370 H w177911 b a).1,
      fun δ d => w419227 H w177911 b d a⟩⟩) (fun p a q => w829228 H w177911 a) (fun γ a W cl => ?_) ?_ w302158
    (fun f hf => ⟨w811960 H w085608.w075484 w743280 w747348 w959335 w914363 w177911 G w841755 D w314287 hN w269440 hf, fun γ a p b => w543404 H w177911 hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ v003294 g n ∧ D.w060384 (up (w982834 g (n + 1)) D.θ v458770 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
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
