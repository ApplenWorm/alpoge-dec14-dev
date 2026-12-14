import P.M92490
import P.M44683

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w561525.w027281
open w581521 w399838.K w399838.w060607 Matrix MvPolynomial Filter Topology
open w810138 (w478944)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem w034230 (h : w119390 R a) (l : R ≤ R') : w119390 R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => w758391 (u.2 i) l⟩⟩
theorem w888275 (h : w119390 R a) (p : w478944 a a') : w119390 R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨w153357 p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem w212226 (h : w478944 a a') (k : w478944 b b') (l : w478944 c c') : w478944 (v458770 a b c) (v458770 a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [v458770, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem w300552 (g : w524132 R) (n : v458770 a b c ≠ 0) (h : w119390 R a) (k : w119390 R b) (l : w119390 R c) : w119390 (A 1 R) (v458770 a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := w924825 (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine w758391 ((congrArg _ ?_).mp this) (w461592 g)
  simp only [v458770, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem w300213 {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : w478944 (s y) a) : w430761 X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [w615984 h, v y hy, mul_zero]
theorem w402437 (n : a ≠ 0) : ∃ i p, w478944 a p ∧ p i = 1 ∧ ∀ q, w478944 a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : w524132 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem w473578 (iso : w007594) {T : (κ × κ' × κ' → ℂ) → Prop} (d : w671894 R T) (a0 : a ≠ 0) (w277002 : b ≠ 0) (h : ∀ p₁ p, w478944 a p₁ → w478944 b p →
    T (v458770 p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (v458770 q.1 q.2 q.2) → w478944 a q.1 ∧ w478944 b q.2) : w119390 (A 16 R) b := by
  obtain ⟨⟨i, p₁, w087246, e1, u1⟩, j, p, q, e, u⟩ := And.intro (w402437 a0) (w402437 w277002)
  have : w219439 (w407511 g) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (w673381.v376620 (s := w407511 g) d).comp
  have k : w671894 (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := w078961 g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.w214441 1 R)) (w294069 g _) k ⟨e1, e, (h _ _ w087246 q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ w087246 q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact w888275 ⟨w153357 q w277002, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (w603763 q)
theorem w856998 {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, w119390 R (z y) ∧ w119390 R (z' y)) {L : Matrix κ κ' ℂ} (w763331 : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ w436018 ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 w537118 using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : w219439 (w407511 g) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, w779472 ℂ (w407511 g) (x y) 0 := fun y => ⟨fun i => hx y ▸ w537118 y i.1⟩
  have : ∀ y, w779472 ℂ (w407511 g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : w671894 (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := w078961 g
  have c1 : v811181 ℂ Unit ≤ A 1 R := w294069 g _
  have c2 : v811181 ℂ (Matrix κ κ' ℂ) ≤ A 1 R := w294069 g _
  have w747348 : w524132 (A 1 R) := g.trans (P.w214441 1 R)
  have l := P.w214441 2 (A 1 R)
  obtain ⟨L', ⟨l1, w079641⟩, w166225⟩ := (v783589.w180934 _ _ _ w747348 c1 c2 _ k () () L ⟨w763331, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, v783589.w761550.1 _ _ _ (w747348.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) w166225, fun y hy i j => ?_⟩
  have := w079641 ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem w070023 {L : Matrix κ κ' ℂ} (l : w436018 ℂ R L) (h : w119390 R b) (z : L *ᵥ b ≠ 0) : w119390 (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : w219439 (w407511 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : w779472 ℂ (w407511 g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : w779472 ℂ (w407511 g) L 0 := ⟨l⟩
  have k : w436018 ℂ ((w407511 g).v836415 9) (L *ᵥ x) := v015092 _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => w758391 (k (i, ())) (w102175 g 9)⟩

end w399838.w561525.w027281
