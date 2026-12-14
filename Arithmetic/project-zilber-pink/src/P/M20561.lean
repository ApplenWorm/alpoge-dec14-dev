import P.M06183
import P.M85110

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.v129527
open Matrix Complex MvPolynomial w581521 w581521.w063846 w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H
open w581521.w624951 hiding w123946
open w581521.w624951.P
open w581521.w234091 (v778588 SL w563233 w023450 w917721 w125699 w608540 w587449 w825642)
open w581521.w234091.w801962 (w636601 w047497 w201548)
open w581521.v783488 (w122178)
open scoped IntermediateField

theorem w107491 {D : w063846} (C : D.v410370) (c : w122178 D) {k R : ℕ} (wz : w023450) (w732350 : w563233) (w : v568754.w654877 D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : w399838.w624951.w376745 C c k R z) (w882505 : w182391 C ζ) (hK : w399838.w624951.w871030 R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : w295602 D.n ℝ) (e : σ ζ = ζ)
    (h : C.w202300 σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := v081207 C c wz w732350 three_pos dvd_rfl w (w057925 w882505.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, w581521.w234091.v778588 c (w456816 C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, w430135, w137746⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact w057925 (hK (IntermediateField.subset_adjoin _ _ (w430135 ν))) e
  have h1 := w137746 x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, w406886.w145791 hQ, ← mQ, ← w201548, ← w137746 x hx,
    show w581521.w234091.v778588 c (w456816 C ∘ I) x' = r * σ (w581521.w234091.v778588 c (w456816 C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem w890828 (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (lv : w581521.F.w249175) (wo : v783488.w580855) (wz : w023450) (w732350 : w563233) (sl : SL) :
    w399838.w624951.w562011 := fun D C c k w R z ζ hq w882505 hK => by
  have H := w107491 C c wz w732350 w hq w882505 hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨w882505, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.w180751 σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, w581521.w234091.v778588 c (w456816 C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := w476118 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := w476118 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.w387038 (M₁ * M₂ * M) k (w456816 C i) := fun i => w995273 lv d₃ (w854350 w i)
  replace f₁ := fun i => w995273 lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => w995273 lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.w202300 σ u M x x' → ∀ w (ι : Type) (F F' : ι → w295602 D.n ℝ → ℂ), 
      (∀ i, D.w387038 (M₁ * M₂ * M) w (F i) ∧ D.w387038 (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.w202300 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (w581521.w234091.v778588 c (F ∘ I) x) * w581521.w234091.v778588 c (F' ∘ J) x' = σ (w581521.w234091.v778588 c (F ∘ J) x) * w581521.w234091.v778588 c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    w732350 D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((w234091.v674970 D (w234091.w964141 C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', w917721 g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (w542547 cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (v481252 D α x) (v481252 D β x') s r → ∀ i, v728589 β k (w456816 C i) x' =
      s * σ (D.w825404 (v083616 α) x) ^ k / D.w825404 (v083616 β) x' ^ k * σ (v728589 α k (w456816 C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [w581521.w624951.v728589, w581521.w624951.v728589, show w456816 C i (v481252 D β x') = s * σ (w456816 C i (v481252 D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have w966260 : ∀ x x', C.w202300 σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, v728589 β k (w456816 C i) x' = s * σ (v728589 α k (w456816 C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, w456816 C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, w456816 C i (v481252 D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (w640331 a hx))
    obtain ⟨I, hI⟩ := wz _ (w640331 a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => w456816 C p.1 x * v728589 α k (w456816 C p.2) x)
      (fun p x => w456816 C p.1 x * v728589 β k (w456816 C p.2) x) (fun p => ⟨w186267 (f₀ _) (f₁ _), w186267 (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (w542547 cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show w456816 C p.1 y' = s * σ (w456816 C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have w247127 : ∀ γ, (∀ i, D.w750543 (v728589 γ k (w456816 C i))) → D.v463352 D γ → ∀ y ∈ D.X,
        w581521.w234091.v778588 c ((fun (p : _ × _) x => w456816 C p.1 x * v728589 γ k (w456816 C p.2) x) ∘ fun l => (I' l, j)) y =
          v728589 γ k (w456816 C j) y ^ (c.N + 1) * w581521.w234091.v778588 c (v401834 C 3 ∘ I') y ∧
        w581521.w234091.v778588 c ((fun (p : _ × _) x => w456816 C p.1 x * v728589 γ k (w456816 C p.2) x) ∘ fun l => (i, I l)) y = v401834 C 3 i y ^ (c.N + 1) *
          (w581521.w234091.v778588 c (v401834 C 3 ∘ I) (v481252 D γ y) / D.w825404 (v083616 γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(w072504 c (fun _ _ _ => mul_comm _ _) h).trans (w367182 c hc ce cn (F := w456816 C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (w367182 c hc ce cn (F := fun l => v728589 γ k (w456816 C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (w147461 c hc ce cn (F := w456816 C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := w247127 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨w694113, w033666⟩ := w247127 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, w694113, w033666, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (w824927 q.1 q₁.1 (n x hx) (w542547 cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (w542547 cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.w825404 (v083616 α) x) ^ k / D.w825404 (v083616 β) x' ^ k = t at E ⊢
    change σ (w581521.w234091.v778588 c (v401834 C 3 ∘ I) (v481252 D α x) * w581521.w234091.v778588 c (v401834 C 3 ∘ I') x * (v401834 C 3 i x * v728589 α k (w456816 C j) x) ^ (c.N + 1)) * _ =
      σ (w581521.w234091.v778588 c (v401834 C 3 ∘ I) (v481252 D α x) * w581521.w234091.v778588 c (v401834 C 3 ∘ I') x * (v401834 C 3 i x * v728589 α k (w456816 C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := w966260 x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := w445484 (J x x' m k _ (Sum.elim (w456816 C) fun i => v728589 α k (w456816 C i)) (Sum.elim (w456816 C) fun i => v728589 β k (w456816 C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := w966260 y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [w581521.w624951.w128421, w581521.w624951.w128421, show w581521.w234091.v778588 c (w456816 C ∘ a.1) x' = r * σ (w581521.w234091.v778588 c (w456816 C ∘ a.1) x) from q.2.2.2 _, show w581521.w234091.v778588 c (Function.update (w456816 C ∘ a.1) a.2.1
    (v728589 β (k + 1) (w456816 C a.2.2))) x' = r * σ (w581521.w234091.v778588 c (Function.update (w456816 C ∘ a.1) a.2.1 (v728589 α (k + 1) (w456816 C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end w399838.w624951.v129527
