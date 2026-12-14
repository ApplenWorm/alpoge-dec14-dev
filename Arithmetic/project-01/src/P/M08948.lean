import P.M33543
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w753229 : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def w834153 : Prop := ∀ (g k n : ℕ) (a b : w901829 g) (f : w541248 g → ℂ) (M : ℝ) (Z : Finset ℂ), a.v014755 → Differentiable ℂ f →
  w175802 v393366 k a b → (∀ w ∈ w624951 g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def w002372 : Prop := w758923 → w231960 → w722121 → w753229 → w834153
def w194828 {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def w593902 : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → w194828 a = w194828 a * (r₀ • 1 + r₁ • b) * w194828 b
def w368684 : Prop := ∀ g, ∃ c : ℕ, ∀ y : w662671 g ℝ, ∃ F : w541248 g → w662671 g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ w624951 g, (w387423 (w990159 w) (w990159 w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → w488775 B (w990159 w) →
    (w488775 μ y → w488775 (B ^ c * μ) (F w)) ∧ (w488775 μ (F w) → w488775 (B ^ c * μ) ((w387423 (w990159 w) (w990159 w) ^ 2) y))
def w467074 : Prop := v804937 → w231960 → w700457 → w593902 → w368684
def w514448 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y Z : ℝ),
  w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (τ₀ false)) → Y ≤ Z → ∃ (v : w662671 g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ w488775 (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, w261936 𝔥 (τ false) ∧ v547096 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def w301083 : Prop := w311857 → w753698 → w758923 → w231960 → w422326 → w514448
def w811967 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 (A : Set G) (B η : ℝ) (v : w662671 g ℤ),
  w889322 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → w681938 (ρ false) A B → w488775 B v → ∀ τ ∈ 𝒯, w488775 B (w040329 (τ false)) →
  w387423 (w040329 (τ false)) (w040329 (τ false)) (w678029 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, v968609 A c γ →
    w488775 η ((w387423 (w040329 (v089970 (ρ false γ).1 (τ false))) (w040329 (v089970 (ρ false γ).1 (τ false))) ^ 2) (w678029 v))) →
  ∀ τ' ∈ 𝒯, w387423 (w040329 (τ' false)) (w040329 (τ' false)) (w678029 v) = 0
def w186321 : Prop := v804937 → v972529 → w699476 → w700457 → w864606 → w678232 → w811967
def w641763 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ),
  w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), w261936 𝔥 (τ false) ∧
    v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, w496948 𝔥 (τ' false)
def w753555 : Prop := w468798.w153466 → w129794 → w753698 → w231960 → w722121 → w422326 → w834153 → w368684 → w514448 → w811967 → w641763
def v481252 (α : Bool → w467740 g) (τ : Bool → w300491 g) : Bool → w300491 g := fun j => v089970 (α j).1 (τ j)
def w082694 : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → w467740 g),
    w161820 c₀ ρ 𝒯 A a τ₀ Y → w161820 c₀ (fun j => w419497 (α j) (ρ j)) (v481252 α '' 𝒯) A (a.map (w177209 (α false))) (v481252 α τ₀) (Y + 1)) ∧
  ∀ (α : w467740 g), ∀ τ ∈ w499241 g, (∀ Y, v721114 (v089970 α.1 τ) Y → v721114 τ Y) ∧
    ∀ 𝔥, w261936 𝔥 τ → ∃ w643958, w773707 (v886128 α.1) 𝔥 w643958 ∧ w261936 w643958 (v089970 α.1 τ)
def w129605 : Prop := w468798.w153466 → w468798.w710860 → v972529 → w997614 → w883580 → w231960 → w722121 → w700457 → w082694
def w460900 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ) (α κ : w467740 g) b 𝔥 N v
  (K : ℕ), w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (v089970 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, w261936 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ w499241 g → (fun j => cond j (v089970 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (v089970 κ.1 b) → s true ≠ v089970 κ.1 (s false) →
  v721114 (s false) (Y ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 →
    ∀ v' : w662671 g ℤ, w046834 K c fun γ =>
      w385141 l (w416691 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * κ * (ρ false γ)⁻¹))
def w172558 : Prop := v972529 → w753698 → w231960 → w700457 → w864606 → w422326 → v508713 → w678232 → w588463 → w793860 → w641763 → w082694 → w460900
def w052181 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ) (α : w467740 g) (T : G) 𝔥 N v
  (K : ℕ), w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (v089970 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, w261936 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (v089970 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → w238469 ((ρ false T).1 - 1) →
  v721114 (s false) (Y ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 →
    w046834 K c fun γ => w385141 l (w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1))
def w360896 : Prop := v972529 → w753698 → w231960 → w700457 → w864606 → w422326 → v508713 → w678882 → w793860 → w641763 → w082694 → w052181
def w807955 : Prop := w468798.w153466 → w166321 → w076158 → w460900 → w052181 → w797647

theorem w325321 (w630743 : w468798.w585370) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w649652 : w468798.w183544) (w258432 : w468798.w106873) (w909598 : w468798.w451262) (w684294 : w468798.w526187)
    (w708567 : w166321) (w002935 : w328428) (w411932 : w883580) (w158765 : w758923) (w180622 : w231960) (ch : w722121)
    (uniq : w312634) (lift : w109474) (hl : w276613) (push : w805170) (move : w274480) (w739387 : w771909) (root : w028416)
    (w454045 : w425352) (w425815 : w613543) (w261685 : w825130) (w954871 : w140994) (w228768 : w511574) (two : w161625) (w942729 : w582107) (w593857 : w465956)
    (short : w877252) (w773225 : w413829) (w317477 : w460411) (w443008 : w908051) (w905648 : w358812) (w059037 : w175945) (w305471 : w061495)
    (sep : w973852) (res : w411425) (w636460 : w241819) (ind : w226838) (bp : w319670) (w535883 : w071543) : w076158 :=
  have _ := w630743
  have w097175 := move hl push
  w535883 w367541 w030712 w258432 w411932 (w954871 w030712 w909598 (w454045 w649652 w739387 root w097175) w425815 (w261685 hl w739387))
    (short w367541 w909598 w411932 w097175 (two w411932 w228768) (w942729 w411932) (w593857 w367541 w030712 uniq (lift w684294))) w180622 ch
    (w905648 w367541 w030712 w180622 (w773225 w158765 w180622) w317477 (w443008 w158765 w180622)) (w059037 w367541 w030712 w684294 uniq) (w305471 w367541 w030712 w158765 w180622) ind
    (bp w739387 sep res w636460) w708567 w002935

theorem w848118 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w599009 : w997614) (w001567 : w660895)
    (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w708567 : w166321) (w535883 : w076158) (w411932 : w883580) (w158765 : w758923) (w180622 : w231960) (ch : w722121)
    (w560378 : w625045) (w403806 : w728931) (pos : w218760) (gram : w699476) (gp : w861625) (t1 : w700457) (w395834 : w303428) (w602365 : w837757)
    (t2 : w887261) (w823203 : w403127) (w618014 : w695368) (w658843 : w450993) (r1 : w350914) (r2 : w831676) (en : w064036) (w525304 : w753229)
    (prop : w002372) (ops : w593902) (w941228 : w467074) (w043647 : w301083) (w436702 : w186321) (w902116 : w753555) (w295277 : w129605)
    (w261492 : w172558) (w705567 : w360896) (w281695 : w807955) : w797647 :=
  have s := w395834 t1
  have w740169 := t2 l1 t1
  have w673979 := w823203 l1 w166225 w285968 w924829 t1 w740169
  have cg := w618014 w602365 w740169 w673979
  have w249014 := w658843 l1 w079641 t1
  have w280975 := gp (pos w560378 w403806) gram
  have e := en l1 w079641 w166225 w285968 w924829 w497427 w485162 w811016 w599009 w001567
  have n := w902116 w367541 w285968 w811016 w180622 ch w673979 (prop w158765 w180622 ch w525304) (w941228 l1 w180622 t1 ops) (w043647 w924829 w811016 w158765 w180622 w673979)
    (w436702 l1 w079641 gram t1 s w249014)
  have m := w295277 w367541 w030712 w079641 w599009 w411932 w180622 ch t1
  w281695 w367541 w708567 w535883 (w261492 w079641 w811016 w180622 t1 s w673979 w280975 w249014 (r1 l1 t1 s w673979 cg w249014) e n m)
    (w705567 w079641 w811016 w180622 t1 s w673979 w280975 (r2 l1 t1 s w673979 cg) e n m)
end w810138.w527224
