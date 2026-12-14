import P.M78849
import P.M20384

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874
open v805736.w446365 (w253824)
variable {D D' E : w063846} {Γ : Subgroup (w473129 D.n)} {𝓕 : Set (w295602 D.n ℝ → ℂ)} (v : w579524)
include v

theorem v080436.w401811 (h : v080436 D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (v089970 γ p) ≤ D.sd p :=
  have k := h.w384715 _ p (L.w115923 (L.w958473 u))
  (h.w788870 v (h.v540313 v u).1.1 (h.v308409 k.1.1 g (h.v540313 v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : w295602 D.n ℝ} (h : w028215 e) (u : x ∈ D.X)
include h u
theorem w183972 {K y z} (k : D'.w496948 K y) (m : z ∈ D'.v460018 K y) : E.sd (w426023 e x z) ≤ E.sd (w426023 e x y) + D'.w457948 K y := by
  have r : w398963 (K.map ((w900012 ℚ e).comp (LinearMap.inr ℚ _ _))) = (w398963 K).map ((w900012 ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [w398963, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (w829578 0 a).trans (congrArg (w426023 e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.w496948 (K.map ((w900012 ℚ e).comp (LinearMap.inr ℚ _ _))) (w426023 e x y) := ⟨(w719340 h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((w936440 h 0 0 a b).trans (congrArg (w426023 e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.w663332 i)
    exact r.ge ⟨_, L.w922871 k.2.2 b j, o ▸ ((w936440 h x 0 y b).trans (congrArg (w426023 e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.w811016 E _ _).2 n
  have w : w426023 e x z ∈ E.v460018 _ (w426023 e x y) := ⟨(w719340 h x z).2 ⟨u, m.1⟩, L.w156905.2 (le_sup_left (b := E.v804134 (w426023 e x y)))
    (r.ge ⟨_, m.2, ((w155990 _ _ _ _).trans (congrArg (w426023 e · _) (sub_self x))).symm⟩)⟩
  have c := (w914503 (w731507 (((v.w811016 E _ _).1 a).1 _ w))).trans ((v.w497427 E _ _ (L.w115923 a)).1 _ w).2.le
  have d : E.w457948 (K.map ((w900012 ℚ e).comp (LinearMap.inr ℚ _ _))) (w426023 e x y) ≤ D'.w457948 K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((w900012 ℝ e).comp (LinearMap.inr ℝ _ _)) (w398963 K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((w252908 h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem w152799 (zp : w789668) {Γ' Δ 𝓕' 𝓖} (g : w478217 e Γ Γ' Δ) (a : v080436 D Γ 𝓕) (a' : v080436 D' Γ' 𝓕') (b : v080436 E Δ 𝓖) {V S}
    (w : w810138.F.w989219 D'.X 𝓕' V) (l : ∀ U y, D'.w496948 U y → V ⊆ w059429 Γ' (D'.v460018 U y) → S ⊆ w059429 Γ' (D'.v460018 U y)) :
    ∃ W, w810138.F.v556251 D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.w496948 U y ∧ T = w059429 Γ' (D'.v460018 U y)) →
      (T ∩ w832418 D'.L D.L x).Nonempty → w810138.F.dim D'.X 𝓕' V + w810138.F.dim D'.X 𝓕' T < w810138.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := w404828 v h g a a' b u w
  obtain ⟨Z, w617143, w020316, w209388⟩ := b.v187697 v zp s
  refine ⟨_, w741610 h v g a' b w617143 u, fun l => w020316 (s2 Z w617143 l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra w501625
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, w426023 e x y ∈ w279451 e (w059429 Γ {x}) V := fun y m => w299174.2 ⟨w828154 _ _ rfl, m⟩
  have w450000 := w209388 _ (o _ y2) w501625
  rw [w873941 v.n1 b.n t] at w450000
  obtain ⟨G, m, rfl, c⟩ := v233583 h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.w384715 _ _ (L.w115923 m)).2, w900787 h m] at w450000
  rw [(a'.w384715 _ _ k).2] at d
  have w456038 : D.sd x ≤ _ := w914503 (w731507 (w546915 h m))
  have w475049 := (w986837 v.n1 a'.n (l _ _ (w697107 h m).1 c)).trans (a'.w384715 _ _ (w697107 h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (w426023 e x (v089970 γ y)) ≤ E.sd (w426023 e x y) := fun γ i y j => by
    have := b.w401811 v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((w719340 h x y).2 ⟨u, j⟩)
    rwa [w055416, v834731] at this
  have w303567 := mv γ i' q j'.1
  have w824431 := mv _ (inv_mem i) _ (w893910 v.lv (a'.g1 i) j.1)
  have w353047 := w140303 h u (w893910 v.lv (a'.g1 i) j.1) f
  obtain ⟨n, w629055⟩ := (v.w497427 D' K y k).1 p j
  have w839076 := w183972 v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [w303234] at w824431
  omega
omit h u in
theorem w671018 (zp : w789668) (h : v080436 D Γ 𝓕) : w902875 D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, w855738⟩ := v592540 ⟨m, L', P, p⟩ D
  have a := w365333 v.lv ((v.w899098 ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := w255969 w855738 v a h.ar
  unfold w989219 at w
  unfold w634093 at s ⊢
  unfold dim v043199 w989219
  rw [h.e] at w ⊢
  rw [w057777] at s ⊢
  exact w152799 v w855738 (v929462 _) zp g (w441847 v a) h (w441847 v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end w581521.v405338
