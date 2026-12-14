import P.M86570
import P.M60607

namespace w595962.v240081.w851218

open w242173.K w123946 Matrix w544855

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (w811617 (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' w315772 w253950 : V (Fin g) → ℂ}

def w098123 (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure w496447 (X : w544855 g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : w463289 X.Ω X.lattice q F
  w628307 : w463289 X.Ω X.lattice q F'
  conj : w276763 σ.1 (X.action σ) F F'

theorem w306190 (c : ℝ) (y : V (Fin g)) :
    (fun x => w098123 F₁ F₂ G₁ G₂ x y) = v159054 c y F₁ * v159054 c y F₂ * (v159054 c (-y) G₁ * v159054 c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← w561525.w958366, w561525.w985354]
    push_cast
    ring_nf
    exact w561525.w287139
  simp only [w098123, v159054, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem w772980 {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : w750543 Ω c F) (h' : w750543 Ω c' G) : w750543 Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, w561525.w958366]
  ring

theorem w987028 (w976298 : w421579 Ω) (h₁ : w463289 Ω L q F₁) (h₂ : w463289 Ω L q F₂)
    (h₃ : w463289 Ω L q G₁) (h₄ : w463289 Ω L q G₂) (y : V (Fin g)) :
    w463289 Ω L (4 * q) fun x => w098123 F₁ F₂ G₁ G₂ x y := by
  have w499379 : w750543 Ω ((4 * q : ℕ) : ℝ) fun x => w098123 F₁ F₂ G₁ G₂ x y := by
    rw [w306190 (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact w772980 (w772980 (h₁.1.v159054 w976298 y) (h₂.1.v159054 w976298 y)) (w772980 (h₃.1.v159054 w976298 (-y)) (h₄.1.v159054 w976298 (-y)))
  refine ⟨w499379, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [v159054] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (v382633 l) (x + y) + sym (v382633 l) (x - y) = 2 * sym (v382633 l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (v382633 l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (v382633 l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (v382633 l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (v382633 l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (v382633 l) (x - y) : ℝ) : ℂ))) := by
    rw [← w561525.w958366, ← w561525.w958366, ← w561525.w958366]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [w098123]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + v382633 l + y = x + y + v382633 l by abel,
    show x + v382633 l - y = x - y + v382633 l by abel]
  ring

theorem w373825 (w976298 : w421579 Ω) (h₁ : w463289 Ω L q F₁) (h₂ : w463289 Ω L q F₂)
    (h₃ : w463289 Ω L q G₁) (h₄ : w463289 Ω L q G₂) (x : V (Fin g)) :
    w463289 Ω L (4 * q) fun y => w098123 F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => w098123 F₁ F₂ G₁ G₂ x y) = fun y => w098123 F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [w098123, add_comm x y, neg_sub]
  rw [e]
  exact w987028 w976298 h₁ h₂ h₃.v651468 h₄.v651468 x

theorem w027034 {u : AddMonoid.End (w811617 (Fin g) ⧸ L)} {n : ℕ} {t t' : w811617 (Fin g)} (h : w492574 u n t t') :
    w492574 u n (-t) (-t') := by
  rw [w492574, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem w102394 {X : w544855 g k Γ} {σ : Γ} (p₁ : w496447 X σ q F₁ F₁') (p₂ : w496447 X σ q F₂ F₂')
    (p₃ : w496447 X σ q G₁ w315772) (p₄ : w496447 X σ q G₂ w253950) {n : ℕ} {t t' : w811617 (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : w492574 (X.action σ) (2 * n) t t') :
    w276763 σ.1 (X.action σ) (fun x => w098123 F₁ F₂ G₁ G₂ x (v382633 t)) fun x => w098123 F₁' F₂' w315772 w253950 x (v382633 t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have w544947 := w027034 m
  have r : v382633 (-t) = -v382633 t := map_neg w313896 t
  have r' : v382633 (-t') = -v382633 t' := map_neg w313896 t'
  rw [w306190 (q : ℝ) (v382633 t), w306190 (q : ℝ) (v382633 t'), ← r, ← r']
  exact w529660 (w529660 (w862492 p₁.w628307 p₁.conj n₀ ht m)
      (w862492 p₂.w628307 p₂.conj n₀ ht m))
    (w529660 (w862492 p₃.w628307 p₃.conj n₀ hn w544947) (w862492 p₄.w628307 p₄.conj n₀ hn w544947))

theorem w143800 {X : w544855 g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.w581457 σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' w315772 w253950 (n : ℕ) (t t' : w811617 (Fin g)),
      w496447 X σ (r ^ 2) F₁ F₁' → w496447 X σ (r ^ 2) F₂ F₂' → w496447 X σ (r ^ 2) G₁ w315772 → w496447 X σ (r ^ 2) G₂ w253950 →
        n ≠ 0 → n • t ∈ X.lattice → w492574 (X.action σ) (2 * n) t t' →
          σ.1 (w098123 F₁ F₂ G₁ G₂ a (v382633 t)) = κ * w098123 F₁' F₂' w315772 w253950 a' (v382633 t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, w568087, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, w568087, fun F₁ F₂ G₁ G₂ F₁' F₂' w315772 w253950 n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (w987028 X.w499241 p₁.form p₂.form p₃.form p₄.form _)
    (w987028 X.w499241 p₁.w628307 p₂.w628307 p₃.w628307 p₄.w628307 _) (w102394 p₁ p₂ p₃ p₄ n₀ ht m)

theorem w965047 {X : w544855 g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.w581457 σ a a')
    (hb : X.w581457 σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' w315772 w253950,
      w496447 X σ (r ^ 2) F₁ F₁' → w496447 X σ (r ^ 2) F₂ F₂' → w496447 X σ (r ^ 2) G₁ w315772 → w496447 X σ (r ^ 2) G₂ w253950 →
        σ.1 (w098123 F₁ F₂ G₁ G₂ a b) = K * w098123 F₁' F₂' w315772 w253950 a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, w568087, hκ⟩ := w143800 ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ w568087, fun F₁ F₂ G₁ G₂ F₁' F₂' w315772 w253950 p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := w373825 X.w499241 p₁.form p₂.form p₃.form p₄.form a
  have hP := w373825 X.w499241 p₁.w628307 p₂.w628307 p₃.w628307 p₄.w628307 a'
  obtain ⟨w306442, w795795, c⟩ := w863404 σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at w795795
  have z := w416337 X.w499241 (w795795.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.w385762 t'
    obtain ⟨t, m, w807418⟩ := w351678 (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := w807418 n hn
    have e₁ := w134051 w795795 c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' w315772 w253950 n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : w306442 b' = κ * w098123 F₁' F₂' w315772 w253950 a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ w795795 c, eq, mul_assoc]

end w595962.v240081.w851218
