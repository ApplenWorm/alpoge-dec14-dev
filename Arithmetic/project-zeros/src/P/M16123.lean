module

public import P.M12880
public import P.M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def w396452 (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def w613539 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → v297605) (δ : ℝ) : v879065 (N' × Unit) :=
  (v879065.v425603 N').mul (w861289 M q δ)

def v665085 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → v297605) (δ : ℝ) (e' : v879065 B)
    (e : v879065 A) : Prop :=
  (push (e'.mul (v879065.v425603 N)) (w396452 φ)).w671985 (e.mul (w613539 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem w236354 {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (w396452 φ) := by
  intro β β' h
  simp only [w396452, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem w896307 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → v297605)
    {δ : ℝ}
    {e' : v879065 B} {e : v879065 A} {ψ' ψ} (w681963 : w725573 e' ψ') (he : w725573 e ψ)
    (w039233 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (w833458 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.w579066 ≤ e.w579066 + δ) : v665085 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (w613539 N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have w147014 : ∀ β β', (∀ l, (e.mul (w613539 N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (w039233 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine w162475 (w236354 hφ) (w681963.mul (w725573.v425603 N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, w396452, w613539, v879065.mul, he.one, v879065.v425603, w861289]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.w371020 h₁
    have hn := congrFun ((w725573.v425603 N').w371020 h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [w861289] using h₄
    have hα : α = (φ β₀).1 :=
      w039233 _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases w833458 l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases w833458 l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := w147014 β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := w147014 β β' h
      rfl
  · simpa [w613539, v879065.mul, v879065.v425603, w861289] using hw

theorem w551072 (A : Type) [Fintype A] : (v879065.v425603 A).w570589 = 0 := by
  simp [v879065.w570589, v879065.v425603]

private theorem w720272 {q : Q → v297605} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (w613539 N' M q δ).w570589 ≤ R := by
  rw [w613539, v879065.w540595, w551072]
  exact max_le hR (Real.iSup_le (w036257 hR hq δ) hR)

theorem w590200 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → v297605} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → v879065 B} {a' : ι → v879065 B} {b : κ → v879065 A}
    {a : ι → v879065 A} (hb : ∀ k, v665085 φ M q δ (b' k) (b k))
    (ha : ∀ i, v665085 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).w570589 ≤ R)
    (ra' : ∀ i, (a' i).w570589 ≤ R)
    (w744003 : ∀ k, (b k).w570589 ≤ R) (w425014 : ∀ i, (a i).w570589 ≤ R) (m : Matrix κ ι ℚ) :
    (w482381 1 b' a' m).ex F 1 ≤ (w482381 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (v879065.v425603 N).w570589 ≤ R := fun _ => (w551072 N).trans_le hR
  have hP : ∀ _ : Unit, (w613539 N' M q δ).w570589 ≤ R := fun _ => w720272 hR hq δ
  have hp : (w482381 1 (fun _ : Unit => w613539 N' M q δ) (fun _ : Unit => w613539 N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [w483122, w613539, w462091, w465424 F zero_le_one, one_mul]
    exact (w969317 F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := w873096 F one_pos b' a' m (fun _ : Unit => v879065.v425603 N)
    (fun _ : Unit => v879065.v425603 N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := w873096 F one_pos b a m (fun _ : Unit => w613539 N' M q δ)
    (fun _ : Unit => w613539 N' M q δ) 1 hR w744003 w425014 hP hP
  rw [w483122, w465424 F zero_le_one, mul_one,
    w710641 F (w236354 hφ)] at h1
  have h3 := w930260.w671985.w222813 F (w590455 (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (w930260.w068577 F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def w623087 (R : ℝ) (e' e : v879065 A) : Prop := ∃ f, e'.w921124 R f ∧ f.w151290 e

theorem w623087.up {R : ℝ} {e' e : v879065 A} (h : w623087 R e' e) (c : ℝ) :
    w623087 R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem w623087.mul {R : ℝ} {e' e : v879065 A} {f' f : v879065 B} (h : w623087 R e' e) (h' : w623087 R f' f) :
    w623087 R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def w312659 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → v297605) (δ R : ℝ) (e' : v879065 B)
    (e : v879065 A) : Prop :=
  ∃ f' f, e'.w671985 f' ∧ v665085 φ M q δ f' f ∧ w623087 R f e ∧ f'.w570589 ≤ R ∧ f.w570589 ≤ R

theorem w981068 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → v297605} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → v879065 B} {a' : ι → v879065 B} {b : κ → v879065 A}
    {a : ι → v879065 A} (hb : ∀ k, w312659 φ M q δ R (b' k) (b k))
    (ha : ∀ i, w312659 φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (w482381 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (w482381 1 b a m).ex F 1 := by
  choose w551588 fb hb1 hb2 w924906 w604278 w957859 using hb
  choose fa' fa w350689 w158765 w773225 ha4 w837709 using ha
  choose gb w535042 w616095 using w924906
  choose ga w601993 w629007 using w773225
  have e1 := w930260.w671985.w222813 F (w590455 (s := 1) hb1 w350689 m) one_pos
  have e2 := w590200 F hφ hR hq hb2 w158765 w604278 ha4 w957859 w837709 m
  have w694113 := w810831 F (s := 1) one_pos hR w535042 w601993 m
  have w033666 := w437336 F (s := 1) one_pos w616095 w629007 m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (w694113.trans
    (mul_le_mul_of_nonneg_right w033666 (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (w930260.w068577 F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem w958912 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem w107249 {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end w357961.v174784.w765066
