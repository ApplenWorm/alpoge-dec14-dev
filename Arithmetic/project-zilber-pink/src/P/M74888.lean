import P.M73891
import P.M80556
import P.M26169

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace w399838.w561525.w523430
open w581521 w399838.K Matrix MvPolynomial Filter Topology w632733.K
open W (v426578 w039537)
open w337339 (hom)
variable {D : w063846} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {y₀ : w295602 D.n ℝ}
  {η : w295602 D.n ℝ → Fin r → ℂ} {𝒞 : w295602 D.n ℝ → Prop}
theorem v343061 [Fintype κ] (c : w688233 D β cd) (z : w524132 Z) {V : w295602 D.n ℝ → κ → ℂ} (w357546 : ∀ i, D.w387038 M w (V · i)) (I₀ : Fin (v426578 D + 1) → κ)
    (m₀ : y₀ ∈ D.X) (n₀ : W.v778588 D β (fun x => V x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (v426578 D + 1) * (Δ * (w * (v426578 D + 1) + 1) ^ v426578 D + 1))
    (l : v426578 D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.w387038 M k (f · i)) → w670450 D f → n ≤ Δ * (k + 1) ^ v426578 D)
    (s : ∀ k ≤ w * d₀, ∀ u, D.w387038 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, w123946 Z (t * V y i)) :
    ∃ k ≤ Fintype.card κ * (w * d₀), ∃ G, D.w387038 M k G ∧ (∃ x ∈ D.X, G x ≠ 0) ∧ ∀ y, 𝒞 y → ∀ J, ∃ a b : ℂ, (w123946 (A 7 Z) a ∧ w123946 (A 7 Z) b) ∧
      b * W.v778588 D β (fun x => V x ∘ J) y ^ w = a * W.v778588 D β (fun x => V x ∘ I₀) y ^ w ∧ (G y ≠ 0 → b ≠ 0) := by
  classical
  choose! t t0 t1 using fun y h => (v y h).2
  obtain ⟨p, p0, p1⟩ : ∃ p : κ → Option (Fin (v426578 D + 1)) → κ, (∀ i, p i none = i) ∧ ∀ i l, p i (some l) = I₀ l :=
    ⟨fun i o => o.elim i I₀, fun _ => rfl, fun _ _ => rfl⟩
  have w684624 : Fintype.card (Option (Fin (v426578 D + 1))) ≤ Z := by simpa using l.1
  have k : ∀ i, ∃ d ≤ d₀, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous d ∧ v071449 (A 4 Z) Q ∧ (∀ x ∈ D.X, eval (fun o => V x (p i o)) Q = 0) ∧
      ∃ x ∈ D.X, eval (fun o => V x (p i o)) (pderiv none Q) ≠ 0 := fun i => by
    obtain ⟨P, a1, a2, a3⟩ := v655071 (Δ := Δ) (w := w) (fun (x : D.X) o => V x (p i o)) fun j m P a b =>
      dim _ m (fun x k => eval (fun o => V x (p i o)) (P k)) (fun k => w029398 (fun o => w357546 _) (a k)) b
    have e0 : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d₀ ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 :=
      ⟨P, a1, hd ▸ a2, fun x m => a3 ⟨x, m⟩⟩
    have ex : ∃ d, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 := ⟨d₀, e0⟩
    have le := Nat.find_min' ex e0
    obtain ⟨P, a1, a2, a3⟩ := Nat.find_spec ex
    obtain ⟨Q, w087246, w105579, w358612, w862949⟩ := w839619 z w684624 (le.trans l.2.1) (x := fun (y : {y // 𝒞 y}) o => t y * V y (p i o)) (fun y o => t1 y y.2 _) a2 a1
      fun y => (hom a2 _ _).trans (mul_eq_zero_of_right _ (a3 y (v y y.2).1))
    have w343697 := s _ (Nat.mul_le_mul_left w le) _ (w029398 (u := fun x o => V x (p i o)) (fun o => w357546 _) w105579) fun y h =>
      (mul_eq_zero.1 ((hom w105579 _ _).symm.trans (w862949 ⟨y, h⟩))).resolve_left (pow_ne_zero _ (t0 y h))
    exact ⟨_, le, Q, w105579, w358612, w343697, w128747 c (u := fun x o => V x (p i o)) (fun o => (w357546 _).1.1) w105579 w087246 w343697
      (fun j a T b e => by_contra fun n => Nat.find_min ex a ⟨T, n, b, e⟩) m₀ (by simp only [p1]; exact n₀)⟩
  choose d d1 Q w087246 w105579 w358612 w862949 using k
  have fg := fun i => w029398 (u := fun x o => V x (p i o)) (fun o => w357546 _) ((w087246 i).pderiv (i := none))
  obtain ⟨x, x1, w838305⟩ := c.w806244 _ fun i => (fg i).1.1
  refine ⟨_, Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul_left w ((Nat.sub_le _ 1).trans (d1 i)), _,
    w951748 Finset.univ fun i _ => fg i, ⟨x, x1, Finset.prod_ne_zero_iff.2 fun i _ e => (w862949 i).elim fun u h => h.2 (w838305 i e u h.1)⟩,
      fun y h J => ?_⟩
  have al : ∀ i o, w123946 (A 6 Z) (eval (fun o => t y * V y (p i o)) (pderiv o (Q i))) := fun i o =>
    w203318 (w770556 (Z := A 5 Z) ((w975141 z).w774495 5) (w684624.trans (w561525.w214441 5 Z)) (w060607.w172116 (w576575 (Z := A 4 Z) ((w975141 z).w774495 4) (w105579 i) o) (w541192 1 4 Z).le)
      fun o => w203318 (t1 y h _) (w561525.w214441 5 Z)) (w541192 1 5 Z).le
  have w568345 := w561525.w214441 6 Z
  refine ⟨_, _, ⟨w541192 1 6 Z ▸ w415696 (Z := A 6 Z) ((w975141 z).w774495 6) (by omega) (l.2.2.trans w568345)
    (a := of fun i k => eval (fun o => t y * V y (p (J i) o)) (pderiv (some k) (Q (J i)))) fun i k => al _ _,
      w541192 1 6 Z ▸ w494144 (Z := A 6 Z) ((w975141 z).w774495 6) (by omega) (l.2.2.trans w568345) fun i => al (J i) none⟩, ?_, fun g =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)⟩
  · rw [← mul_pow, ← mul_pow]
    refine congrArg (· ^ w) (w151649 (ρ := fun k => row β (V · (I₀ k)) y) (ρ' := fun i => row β (V · (J i)) y) fun i => ?_)
    have := w152799 c (u := fun x o => V x (p (J i) o)) (fun o => (w357546 _).1.1) (w087246 _) (w358612 _) (v y h).1
    simp only [Fintype.sum_option, p0, p1] at this
    simp only [hom (w087246 _).pderiv, mul_smul, ← Finset.smul_sum, ← smul_add, this, smul_zero]
  · rw [zero_sub, hom (w087246 _).pderiv]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (t0 y h)) (Finset.prod_ne_zero_iff.1 g _ (Finset.mem_univ _)))
theorem w802733 (z : w524132 Z) {r' a : ℕ} {η₁ : w295602 D.n ℝ → Fin r → ℂ} {η' : w295602 D.n ℝ → Fin r' → ℂ} (p : 0 < a) (l : a ≤ Z ∧ r' ≤ Z)
    (h : w309431 D (w123946 Z) 1 η' fun y i => η y i ^ a) (h' : w309431 D (w123946 Z) 1 η' fun y i => η₁ y i ^ a) : ∃ k : ℂ, k ≠ 0 ∧ ∀ y ∈ D.X, w119390 Z (η' y) →
      ∃ s : ℂ, s ≠ 0 ∧ (∀ i, w123946 (A 3 Z) (s * η y i)) ∧ ∀ i, w123946 (A 3 Z) (s * (k * η₁ y i)) := by
  obtain ⟨t, P, t0, e⟩ := h
  obtain ⟨t', P', t1, e'⟩ := h'
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (t / t') p
  refine ⟨k, fun u => div_ne_zero t0 t1 (by rw [← hk, u, zero_pow p.ne']), fun y m ⟨_, σ, s0, s1⟩ => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (σ / t) p
  have al : ∀ (T : MvPolynomial (Fin r') ℂ) (u : ℂ), T.IsHomogeneous 1 → (∀ μ, w123946 Z (T.coeff μ)) → u ^ a = σ * eval (η' y) T →
      w123946 (A 3 Z) u := fun T u a b e => w541192 2 1 Z ▸ w962425 (Z := A 1 Z) ((w975141 z).w774495 1) p (l.1.trans (w561525.w214441 1 Z)) (w770556 z (by simpa using l.2)
        ⟨a.totalDegree_le.trans (le_trans (by decide) z), b⟩ s1) (by rw [hom a, pow_one, e])
  refine ⟨s, fun u => div_ne_zero s0 t0 (by rw [← hs, u, zero_pow p.ne']), fun i => al _ _ (e i).1 (e i).2.1 ?_,
    fun i => al _ _ (e' i).1 (e' i).2.1 ?_⟩
  · rw [mul_pow, hs, show η y i ^ a = _ from (e i).2.2 y m]; field_simp
  · rw [mul_pow, mul_pow, hs, hk, show η₁ y i ^ a = _ from (e' i).2.2 y m]; field_simp
end w399838.w561525.w523430
