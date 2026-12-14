import P.M64320
import P.M77392
import P.M94434
import P.M87340
import P.M33808

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w891328.w027281
open w581521 w399838.K MvPolynomial w581521.w964983.P w581521.w632733.K Function
open w909238 (w915899)
open v783488.w851393 (w206181)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem w231847 (h : w284578 Φ j x u) {s : ℂ} (s0 : s ≠ 0) : w284578 Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem w996874 (h : w284578 Φ j x u) : w682678 Φ x u := by simpa using h 1 one_ne_zero
theorem w951706 (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def w719490 (p : (w463224 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := w682678 (w855738 p.1) p.2.1 p.2.2
def v801397 (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : w463224 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → w719490 (c, s • x, s ^ j • u)
def w270133 (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (w463224 (κ ⊕ Option μ) d → ℂ) × (w463224 (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : w463224 (κ ⊕ Option (μ ⊕ μ)) d → ℂ, v801397 Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, w719490 (c, x, w) →
    w719490 (p.1, x, fun q a => w q (.inl a)) ∧ w719490 (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [w439279 w864701 s] [w219439 s (Fintype.card κ) 2] [w219439 s d 2] [w219439 s N 2]
theorem w014341 [w219439 s (Fintype.card μ) 3] : w671894 (s.v836415 40) (w719490 (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : w671894 (s.v836415 40) fun p : (w463224 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (w855738 p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := w946645 s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (w855738 p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : w671894 (s.v836415 0) Y) [w219439 s j 2]
include h
theorem w415863 [w219439 s (Fintype.card μ) 3] : w671894 (s.v836415 50) (v801397 (μ := μ) (d := d) Y j N) := by
  have := (w673381.v376620 (s := s) h).comp
  have := (w673381.v376620 (s := s) (w014341 (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold v801397
  exact w946645 s 50
theorem w795605 [n : w219439 s (Fintype.card μ) 2] : w671894 (s.v836415 60) (w270133 (μ := μ) (d := d) Y j N) := by
  have := (w673381.v376620 (s := s) h).comp
  have := (w673381.v376620 (s := s) (w415863 (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (w673381.v376620 (s := s) (w014341 (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : w219439 s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (w673381.v376620 (s := s) (w014341 (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold w270133
  exact w946645 s 60
end
variable {D : w063846} {M k N b : ℕ} {μ : Type} {u : w295602 D.n ℝ → Fin N → μ → ℂ} {γ : w473129 D.n} (cn : w964983.w731612)
include cn
theorem w058090 (g : γ ∈ D.w499190 M) (i : Injective (u D.y₀)) {q a : Fin N} (h : w737117 D k u γ q a) (q' : Fin N) : w737117 D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (w733844 cn (w206181 g) w350410).1) ((h _ w350410).symm.trans (e _ w350410))), fun e => e ▸ h⟩
theorem w249684 (ge : w317122 D M b) (h : ∀ γ ∈ D.w499190 M, w421579 b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, w737117 D k u γ q (e q)) (g : γ ∈ D.w499190 M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, w737117 D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.w499190 M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, w737117 D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [v834731, show w964983.v930430 D 1 = 1 from L.w533388, w827375 cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [w963817, p q _ (w893910 (w206181 a') m), p' _ y m, smul_smul, ← mul_pow, w099627, (w733844 cn (w206181 a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem w750059 (w553143 : w470326) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (w774495 : w524132 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (w685942 : w671894 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, v801397 Y j N (a i)) →
      ∃ i l, i ≠ l ∧ w270133 Y j N (a i, a l)) {a : w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : v801397 Y j N a) :
    ∃ a', v801397 Y j N a' ∧ v071449 (A 20 b) (w855738 a') ∧ (w270133 Y j N (a, a') ∨ w270133 Y j N (a', a)) := by
  have e0 : (w407511 w774495).v836415 0 = b := rfl
  have nn : ∀ a i, a ≤ b → w219439 (w407511 w774495) a i := fun a i h => ⟨(h.trans e0.ge).trans (w407511 w774495).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : w219439 (w407511 w774495) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨o097893 _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : w219439 (w407511 w774495) c 9 := ⟨t1.trans (o097893 _ _ _)⟩
  have l1 : Fintype.card (w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := w294069 w774495 _
  have w079641 : N.factorial ^ c ≤ A 1 b := w294069 w774495 _
  have w166225 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := w294069 w774495 _
  have d0 : w671894 ((w407511 w774495).v836415 0) Y := P.w377051 w685942 e0.ge
  have d2 := P.w377051 (w795605 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (w407511 w774495) d0) (w102175 w774495 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.w377051 (w415863 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (w407511 w774495) d0) (w102175 w774495 50)
  obtain ⟨a', p, q, e⟩ := w553143 _ (A 1 b) _ (v801397 Y j N) (w270133 Y j N) (w774495.trans (P.w214441 1 b)) l1 w079641 d1 d2 h a g
  exact ⟨a', p, w584807 (fun i => w060607.w758391 (q (i, ())) ((w561525.w541192 9 1 b).trans_le (w561525.w599283 (by omega) b))) (w166225.trans (w561525.w599283 (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : v568754.w654877 D M θ k)
theorem w223984 {y} (hy : y ∈ D.X) : θ y ∈ w915899 D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem v604374 (sym : w190434) {v : _ → Fin N → ν → ℂ} (s : w681938 D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : w463224 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, v801397 (· ∈ w915899 D.X θ) j N c ∧ ∀ y ∈ D.X, w284578 (w855738 c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : w463224 _ (N * (j + 1)) → ℂ, w855738 c = Φ := ⟨_, w063568 d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => w951706 (i y hy) (pow_ne_zero j t0) e, fun s s0 => w231847 (h y hy) t0 s s0⟩
variable (w181818 : w972990) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include w181818 n0
theorem w277002 {c : w463224 (Fin r ⊕ Option ν) d → ℂ} (h : v801397 (· ∈ w915899 D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, w681938 D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ w878349 (w855738 c) D v θ j :=
  w181818 D M k _ _ θ j N (w855738 c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (w223984 hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, w682678 Φ x u → Injective u →
  ∀ u', w682678 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem w546767 (sym : w190434) (ge : w317122 D M b) {T : Finset (w473129 D.n)} (t2 : ∀ g, g ∈ T ↔ w421579 b g)
    (a : Fin (N.factorial ^ T.card + 1) → w463224 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, v801397 (· ∈ w915899 D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ w270133 (· ∈ w915899 D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => w277002 W w181818 n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have w554971 : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := v604374 W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    w249684 cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ w554971
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (w951706 (w554971 y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (w951706 (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (w951706 (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (w059037 : w632733.w363655) {u : _ → Fin N → Fin m → ℂ} {Γ o} (w321856 : w775528 D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, w284578 Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ w682678 Φ (θ y) v) (g g' : Fin m → ν) {c : w463224 (Fin r ⊕ Option ν) d → ℂ}
    (gc' : v801397 (· ∈ w915899 D.X θ) j N c) (h : ∀ x ∈ w915899 D.X θ, ∀ w : Fin N → ν → ℂ, w682678 (w855738 c) x w →
      w682678 Φ₀ x (fun q => w q ∘ g) ∧ w682678 Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', w775528 D M (k * j) u' Γ o' ∧ w878349 Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := w321856
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, ch⟩ := w632733.K.ex w059037 hβ
  obtain ⟨w, ⟨w247127, w187560⟩, -, w850106, C, w392929⟩ := w277002 W w181818 n0 gc'
  obtain ⟨y₀, m₀, w806244⟩ := ch.w806244 (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (v549765 D).sub_mem (w247127 _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (w996874 (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (w223984 m₀) _ (w996874 (w850106 y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (w806244 (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (w223984 hy) _ (w996874 (w850106 y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, w737117 D (k * j) w γ q q' → w737117 D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.w499190 M, ∀ q q', w737117 D (k * j) u γ (f q) (f q') ↔ w737117 D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := w187560 γ a
    have t : w737117 D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (w893910 (w206181 a) hy), p q y hy]; rfl
    exact (w058090 cn a (inj _ w350410) t _).trans (f.injective.eq_iff.trans (w058090 cn a (i' _ w350410) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => w247127 q _, fun γ a => (w187560 γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (w850106 y hy t t0)).2, C, fun y hy => le_trans ?_ (w392929 y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] w855738 A
theorem w330328 (w059037 : w632733.w363655) {u : _ → Fin N → Fin m → ℂ} {Γ o} (w321856 : w775528 D M (k * j) u Γ o) {c₀ c : w463224 (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, w284578 (w855738 c₀) j (θ y) (u y)) (gc : v801397 (· ∈ w915899 D.X θ) j N c)
    (e : w270133 (· ∈ w915899 D.X θ) j N (c₀, c) ∨ w270133 (· ∈ w915899 D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', w775528 D M (k * j) u' Γ o' ∧ w878349 (w855738 c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ w682678 (w855738 c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (w223984 hy)
    exact ⟨v, fun _ _ => a _ _, w996874 (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W w181818 n0 @pm w059037 w321856 p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W w181818 n0 @pm w059037 w321856 p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem w333457 (w059037 : w632733.w363655) (sym : w190434) (w553143 : w470326) {u : _ → Fin N → Fin m → ℂ} {Γ o} (w774495 : w524132 b) (l : D.n + r + j + N + m ≤ b)
    (ge : w317122 D M b) (w685942 : w671894 b (· ∈ w915899 D.X θ)) (w321856 : w775528 D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', v071449 (A 20 b) Φ ∧ w775528 D M (k * j) u' Γ o' ∧ w878349 Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := v604374 W sym w321856.1 w321856.2.1
  obtain ⟨T, t1, t2⟩ := w463310.w414867 D.n b
  have w605533 := w546767 (j := j) (ν := Fin m) cn W w181818 n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := w750059 (Y := (· ∈ w915899 D.X θ)) w553143 w774495 l t1 w685942 w605533 g₀
  obtain ⟨u', o', h⟩ := w330328 cn W w181818 n0 @pm w059037 w321856 p₀ gc e
  exact ⟨w855738 c, u', o', al, h⟩
omit W n0 pm
theorem w105508 (w059037 : w632733.w363655) (sym : w190434) (w107538 : w951829) (w553143 : w470326) : w915041 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact w333457 cn W w181818 B.model.ne (fun h i => ((w107538 _ _ _ _ _ _ h).2.1 i).2) w059037 sym w553143

end w399838.w891328.w027281
