module

public import P.M12880
public import P.M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def w396452 (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def w613539 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → v297605) (δ : ℝ) : v879065 (N' × Unit) :=
  (v879065.v425603 N').mul (w861289 M q δ)

def v665085 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → v297605) (δ : ℝ) (e' : v879065 B) (e : v879065 A) : Prop :=
  (push (e'.mul (v879065.v425603 N)) (w396452 φ)).w671985 (e.mul (w613539 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem w236354 {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (w396452 φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem w896307 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → v297605) {δ : ℝ}
    {e' : v879065 B} {e : v879065 A} {ψ' ψ} (w681963 : w725573 e' ψ') (he : w725573 e ψ)
    (w039233 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (w833458 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.w579066 ≤ e.w579066 + δ) : v665085 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (w613539 N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have w147014 : ∀ β β', (∀ l, (e.mul (w613539 N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (w039233 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine w162475 (w236354 hφ) (w681963.mul (w725573.v425603 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (w861289 M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((w725573.v425603 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.w371020 h₁
    have h₂ := (w725573.v425603 N').w371020 h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := w039233 _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (w833458 l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases w833458 l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [w147014 β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [w147014 β β' h]
  · change e'.w579066 + 0 ≤ e.w579066 + (0 + δ)
    rwa [add_zero, zero_add]

theorem w551072 (A : Type) [Fintype A] : (v879065.v425603 A).w570589 = 0 := by simp [v879065.w570589, v879065.v425603]

private theorem w720272 {q : Q → v297605} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (w613539 N' M q δ).w570589 ≤ R := by
  rw [w613539, v879065.w540595, w551072]
  exact max_le hR (Real.iSup_le (w036257 hR hq δ) hR)

theorem w590200 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → v297605} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → v879065 B} {a' : ι → v879065 B} {b : κ → v879065 A} {a : ι → v879065 A} (hb : ∀ k, v665085 φ M q δ (b' k) (b k))
    (ha : ∀ i, v665085 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).w570589 ≤ R) (ra' : ∀ i, (a' i).w570589 ≤ R)
    (w744003 : ∀ k, (b k).w570589 ≤ R) (w425014 : ∀ i, (a i).w570589 ≤ R) (m : Matrix κ ι ℚ) :
    (w482381 1 b' a' m).ex F 1 ≤ (w482381 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (w873096 F (s := 1) one_pos b' a' m (fun _ : Unit => v879065.v425603 N) (fun _ : Unit => v879065.v425603 N) 1
    hR rb' ra' (fun _ => (w551072 N).trans_le hR) fun _ => (w551072 N).trans_le hR).1
  have down := (w873096 F (s := 1) one_pos b a m (fun _ : Unit => w613539 N' M q δ)
    (fun _ : Unit => w613539 N' M q δ) 1 hR w744003 w425014 (fun _ => w720272 hR hq δ) fun _ => w720272 hR hq δ).2
  have mid := w930260.w671985.w222813 F (w590455 (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (v908891 1 (w613539 N' M q δ) (w613539 N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [w613539, w462091, w465424 F zero_le_one, one_mul]
    exact w969317 F hR hq δ one_pos
  rw [w483122, w465424 F zero_le_one, mul_one, w710641 F (w236354 hφ)] at up
  rw [w483122] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (w930260.w068577 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def w623087 (R : ℝ) (e' e : v879065 A) : Prop := ∃ f, e'.w921124 R f ∧ f.w151290 e

theorem w623087.up {R : ℝ} {e' e : v879065 A} (h : w623087 R e' e) (c : ℝ) : w623087 R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem w623087.mul {R : ℝ} {e' e : v879065 A} {f' f : v879065 B} (h : w623087 R e' e) (h' : w623087 R f' f) :
    w623087 R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def w312659 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → v297605) (δ R : ℝ) (e' : v879065 B) (e : v879065 A) : Prop :=
  ∃ f' f, e'.w671985 f' ∧ v665085 φ M q δ f' f ∧ w623087 R f e ∧ f'.w570589 ≤ R ∧ f.w570589 ≤ R

theorem w981068 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → v297605} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → v879065 B} {a' : ι → v879065 B} {b : κ → v879065 A} {a : ι → v879065 A} (hb : ∀ k, w312659 φ M q δ R (b' k) (b k))
    (ha : ∀ i, w312659 φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (w482381 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (w482381 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ w877967 w383628 w190067 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ w120427 w686605 using ha
  choose b₃ w877967 w207071 using w877967
  choose a₃ ha₃ w350645 using ha₃
  have h₁ := w930260.w671985.w222813 F (w590455 (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := w590200 F hφ hR hq hb₂ ha₂ w383628 w120427 w190067 w686605 m
  have h₃ := w810831 F (s := 1) one_pos hR w877967 ha₃ m
  have h₄ := w437336 F (s := 1) one_pos w207071 w350645 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w930260.w068577 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem w958912 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem w107249 {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end w357961.v174784.w765066
