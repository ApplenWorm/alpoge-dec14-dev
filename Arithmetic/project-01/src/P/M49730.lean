import P.M60607
import P.M86570
import P.M73764

namespace w595962.v240081

open w242173.K w123946 Matrix w544855

namespace w656138

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {Y : w544855 g' k' Γ}
  {φ : Hom Y X}

theorem w335208 (hφ : φ.v917309) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : w463289 X.Ω X.lattice q F) : w463289 Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := w750543.v227210 Y.w499241 (α := Unit) (W := fun _ => X.Ω) (fun _ => X.w499241) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [v159054, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (v382633 l) a, φ.w871221]
    exact e

theorem w663296 {σ : Γ} {n : ℕ} {a a' : w811617 (Fin g')} (h : w492574 (Y.action σ) n a a') :
    w492574 (X.action σ) n (φ.w129731 a) (φ.w129731 a') := by
  unfold w492574
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem w876077 {σ : Γ} {F F' : V (Fin g) → ℂ} (h : w276763 σ.1 (X.action σ) F F') :
    w276763 σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.w129731 a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.w871221]
  exact hn _ (w663296 m)

theorem w913894 (hφ : φ.v917309) {σ : Γ} {b b' : V (Fin g')} (h : Y.w581457 σ b b') :
    X.w581457 σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, w568087, hκ⟩ := h r r₀ hr
  exact ⟨κ, w568087, fun F F' hF hF' c =>
    hκ _ _ (w335208 hφ hF) (w335208 hφ hF') (w876077 c)⟩

private theorem w161633 (x : V (Fin g')) (i : Fin g') :
    sym (v382633 ((Pi.single i 1, 0) : w811617 (Fin g'))) x = x.2 i := by
  simp [sym, v382633, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem w237448 (x : V (Fin g')) (i : Fin g') :
    sym (v382633 ((0, Pi.single i 1) : w811617 (Fin g'))) x = -x.1 i := by
  simp [sym, v382633, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem w055758 (hφ : φ.v917309) {x : V (Fin g')} (h : φ.real x ∈ X.v610481) :
    x ∈ Y.v610481 := by
  obtain ⟨l, hl, e⟩ := (w544855.w030019 (X := X)).1 h
  have key (a : w811617 (Fin g')) : sym (v382633 a) x = w419095 (φ.w129731 a) l := by
    rw [← hφ.isometry, φ.w871221, ← e, w591926]
  obtain ⟨m, hm⟩ : ∃ m : w811617 (Fin g'), v382633 m = x := by
    refine ⟨(fun i => -w419095 (φ.w129731 (0, Pi.single i 1)) l, fun i => w419095 (φ.w129731 (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [v382633, Rat.cast_neg]
      rw [← key, w237448, neg_neg]
    · simp only [v382633]
      rw [← key, w161633]
  refine (w544855.w030019 (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : v382633 (φ.w129731 m) = v382633 l := by rw [← φ.w871221, hm, e]
  rw [w225778 this]
  exact hl

theorem w245056 (ex : w024326) (un : w436331) (hφ : φ.v917309) {b : V (Fin g')} :
    X.w847327 (φ.real b) ↔ Y.w847327 b := by
  refine ⟨fun h σ => ?_, fun h σ => w913894 hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.v610481 :=
    ((un _ _ _ X σ).1 _ _ _ _ (w913894 hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.v610481 := w055758 hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem w753272 (hφ : φ.v917309) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.w731894 r F) : Y.w731894 r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, w485201, form, H, hH, w990904⟩ := h
  refine ⟨r₀, w485201, fun l => w335208 hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := w990904 σ hσ
  exact ⟨d, d₀, fun l => w876077 (hd l)⟩

theorem w539447 {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    w502703 (fun l => F l ∘ φ.real) b η ↔ w502703 F (φ.real b) η := by
  simp only [w502703, Function.comp_apply, map_nsmul]

theorem w801959 (w384715 : w956239) (w484899 : w379968) (hφ : φ.v917309) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.w847327 b) (η : ℝ) : X.w914227 (φ.real b) η ↔ Y.w914227 b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => w539447.1 (h.2 r ι _ (w753272 hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := w384715 _ _ _ X 2 two_ne_zero even_two
  refine (w484899 _ _ _ Y b η hb).1 2 (w529675 (Fin g) 2) (fun l => w871485 2 X.Ω l ∘ φ.real) i₀
    (w753272 hφ rat) (fun x => zero (φ.real x)) ?_
  exact w539447.2 (h.2 2 _ _ rat)

end w656138

theorem w013556 : w024326 → w436331 → w956239 → w379968 → w656138 := by
  intro ex un w384715 w484899 g k Γ X g' k' Y φ b hφ
  exact ⟨w656138.w245056 ex un hφ, fun i₀ hb η => w656138.w801959 w384715 w484899 hφ i₀ hb η⟩

end w595962.v240081
