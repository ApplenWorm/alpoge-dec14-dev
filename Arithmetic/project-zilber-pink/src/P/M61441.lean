import P.M07028

set_option autoImplicit false
noncomputable section
namespace w837530
open w175273 w581521 w175273.w892357
open w399838 (w524132 w265480 w733626)
open w299695 (E)
attribute [local irreducible] w299695.E

theorem w861244 (h0 : w228282.w642562.v019152) (l1 : w436873) (w379032 : w930873) (pt : v441779) (w764469 : w848255) (all : w056784.w866334) {Φ : ℕ → ℕ} {S : w911996} (w779923 : w265480 Φ) (fac : w999565 Φ S)
    (w695730 : w033789 Φ S) (deg : w455825 Φ S) (w791791 : w052837 Φ S) (w787558 : w651851 Φ S) : w133879 (w733626 (w399838.v023688 (w733626 Φ))) S := by
  intro g M lv a _ R w785716
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := w308532 w779923
  have g2 := w603612 g1
  have w641148 := (w056784.P.w208754 lv w785716.1.1).1
  have lF := fun x => (w576097 w779923 x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have w494532 : R ≤ b := (lF R).trans hb.ge
  have w128421 : w524132 b := w641148.trans w494532
  have w779527 : E 1 b ≤ Φ b := w029068 (m := 0) w779923 w128421 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = w399838.v023688 (w733626 Φ) (Φ b) := ⟨_, rfl⟩
  have w910061 : Φ b ≤ c := (w576097 g2 _).le.trans hc.ge
  have cc := ((lF b).trans w910061).trans (w576097 g1 c).le
  have fb := w262448 w785716 w494532
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, w056784.w294455 x 𝒢 → x ≤ y → w056784.w294455 y 𝒢 :=
    fun h l P u => ⟨w056784.P.w095371 (h P u).1 l l, (h P u).2⟩
  have p := w764469 Φ f.v657442 _ c w779923 (w128421.trans (lF b)) w910061 (cn b fb) (hc ▸ pt Φ f.v657442 _ w779923 (w128421.trans (lF b)) (cn b fb) (w787558 g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, w570428⟩ := w791791 g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(w056784.P.w273801 h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) w910061), w570428⟩)
    fun R' l => (w695730 g M (lv.mono (by norm_num) le_rfl) a f R' (w262448 fb ((lF b).trans l))).1
  have w097175 : ∀ Z N N', N ≤ N' → f.v657442.w632472 Z N → f.v657442.w632472 Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨w228282.w622667 v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R w785716
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec w128421 ((cn R w785716).1.trans hb.ge) cc (w097175 _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (w379032 g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) w097175 (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, w456038, w475049⟩, p2⟩, w042049⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, w456038.trans u, w475049⟩, p2⟩, w042049⟩) fun μ m 𝒢 u => p μ (m.trans w779527) 𝒢 (pu u w779527)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans w494532) 𝒢 (pu h𝒢 w494532) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(w056784.P.w273801 h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, w733626 Φ y ≤ w399838.v023688 (w733626 Φ) y := fun y => w324098 (m := 99) w779923 (by omega)
  have v0 : ∀ y, Φ y ≤ w399838.v023688 (w733626 Φ) y := fun y => w324098 (m := 1) w779923 (by omega)
  have w := w029068 (k := 3) g2 (w128421.trans cc) ((v1 c).trans (w922984 g2 (hc.le.trans (w922984 g2 ((v0 b).trans (w922984 (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (w805401 (n := 99) g2 (by norm_num) R)
end w837530
