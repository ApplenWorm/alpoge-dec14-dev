import P.M55354
import P.M91966
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w258468.w623318
open MvPolynomial w419881.w688233 w341306.w618655.w963808

section w395860
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def w143419 (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def w588463 (o : κ) : Prop := ∃ z q, w143419 P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def w678882 (o : κ) : Prop := ∀ z q, w143419 P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def w345090 (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def w355143 : Prop := ∀ z c q, w143419 P A z c q → w345090 F c q
def w255866 (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def w229600 (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, w255866 F c q w → (∀ j, w (J j) = 0) → w = 0
def w886707 (n : ℕ) : Prop := ∀ c q, w345090 F c q → w229600 F n c q
def w141886 (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ w588463 P A Q o ∧ w678882 P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ w355143 P A F ∧ w886707 F n
def w506625 (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ w141886 P A ν b n o
end w395860

theorem w625997 (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, w506625 P (Fin b) b n (0 : Fin (M + 1))) ↔ w452652 b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, w080042, w773159⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, w080042,
      fun c q h => (w773159 c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, w080042, w773159⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, w080042,
      fun c q h => (w773159 c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def w727035 (Γ : w632472) {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  w309431 (Γ.w899098 κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : w632472} {ι κ ν : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] [∀ a, w707904 (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : w419881.w688233.w032377)
include K
theorem w593282 {Δ : w632472} {σ : Δ.α → Γ.α} (μ : v838904 Γ Δ σ) (h : w727035 Γ A) {j : ∀ x, κ (σ x)} (hj : w063846 Δ j) :
    w309431 Δ fun x => A (σ x) (j x) := by
  have m := w899098 K μ hj
  unfold w727035 at h
  have a := w978985 K m h
  exact a
theorem w561526 {Δ : w632472} {σ : Δ.α → Γ.α} (μ : v838904 Γ Δ σ) (h : w727035 Γ A) : w727035 Δ fun x => A (σ x) := by
  have m := v879687 K μ (m768693 K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := w945577 K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := w593282 K m h d
  exact a
theorem w035813 (h : w727035 Γ A) (hc : w063846 Γ c) : w309431 Γ fun a => A a (c a) := w593282 K (w677318 K) h hc
theorem w546448 (t : w568236 Γ ι) (t' : w568236 Γ κ) (hb : w417231 Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, w727035 Δ A → w418122 Δ fun x => Φ (σ x) (A x)) :
    w418122 Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := w793956 K (w465199 K t) hb
  have e := ((K.w455305 Γ ι t).1 b hb).1
  refine v694194 (w994915 K y t' (Φ := fun a x => Φ a fun j => v752736 (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => v752736 (x u j)) ?_
    have m := m768693 K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := v879687 K μ m
    have d := w945577 K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := w843459 K m hx
    have r := w211175 K x₁ d
    have t₁ := v685860 K M t
    have b₁ := w408590 K M hb
    have a := w077763 K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem w704406 (t : w568236 Γ ι) (t' : w568236 Γ κ) (hP : w309431 Γ P) (hA : w727035 Γ A) (hz : w295602 Γ z) (hc : w063846 Γ c) (hq : w295602 Γ q) :
    w418122 Γ fun a => w143419 (P a) (A a) (z a) (c a) (q a) := by
  have a1 := w317680 K (w801414 K t hP hz)
  have e := w801414 K t (w035813 K hA hc) hz
  have a2 := o153732 K (w317680 K e)
  have a3 := w405410 K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := v401834 K μ e
    have q₁ := w002448 K μ hq hi
    have p := w593282 K μ hA hi
    have t₁ := v685860 K μ t
    have z₁ := w427383 K μ hz
    have a := w465306 K (w716089 K e₁ q₁) (w801414 K t₁ p z₁)
    exact a
  have a := w464246 K a1 (w464246 K a2 a3)
  exact a
theorem w801616 (t : w568236 Γ ι) (t' : w568236 Γ κ) (hP : w309431 Γ P) (hA : w727035 Γ A) (hQ : w727035 Γ Q) (hc : w063846 Γ c) :
    w418122 Γ fun a => w588463 (P a) (A a) (Q a) (c a) := by
  have q0 := w035813 K hQ (w960033 K (Γ := Γ) (ι := ι))
  refine w746138 K t (Φ := fun a z => ∃ q, w143419 (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := v685860 K μ t'
  refine w746138 K y (Φ := fun u q => w143419 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := v879687 K μ μ'
  have t₁ := v685860 K M t
  have t₂ := v685860 K M t'
  have P₁ := w978985 K M hP
  have A₁ := w561526 K M hA
  have z₁ := w427383 K μ' hz
  have c₁ := w479058 K M hc
  have q₁ := w978985 K M q0
  have a1 := w704406 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := w405410 K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := o153732 K (w317680 K (w002448 K m hq hi))
    exact a
  have a3 := o153732 K (w317680 K (w801414 K t₂ q₁ hq))
  have a := w464246 K a1 (w464246 K a2 a3)
  exact a
theorem w470505 (t : w568236 Γ ι) (t' : w568236 Γ κ) (hP : w309431 Γ P) (hA : w727035 Γ A) (hQ : w727035 Γ Q) (hc : w063846 Γ c) :
    w418122 Γ fun a => w678882 (P a) (A a) (Q a) (c a) := by
  have q0 := w035813 K hQ (w960033 K (Γ := Γ) (ι := ι))
  refine w248713 K t (Φ := fun a z => ∀ q, w143419 (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := v685860 K μ t'
  refine w248713 K y (Φ := fun u q => w143419 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := v879687 K μ μ'
  have t₁ := v685860 K M t
  have t₂ := v685860 K M t'
  have P₁ := w978985 K M hP
  have A₁ := w561526 K M hA
  have Q₁ := w561526 K M hQ
  have z₁ := w427383 K μ' hz
  have c₁ := w479058 K M hc
  have q₁ := w978985 K M q0
  have a1 := w704406 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := w801414 K t₂ q₁ hq
  have a2 := w405410 K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := w853378 K hi
    have p := w593282 K m Q₁ s
    have t₃ := v685860 K m t₂
    have q₂ := w427383 K m hq
    have e₁ := w801414 K t₃ p q₂
    have e₂ := w002448 K m z₁ hi
    have e₃ := v401834 K m e
    have a := w465306 K e₁ (w716089 K e₂ e₃)
    exact a
  have a := v825352 K a1 a2
  exact a
theorem w449150 (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hF : w727035 Γ F) (hc : w063846 Γ c) (hq : w295602 Γ q) : w418122 Γ fun a => w345090 (F a) (c a) (q a) :=
  w405410 K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := w479058 K μ hc
    have d := v159405 K c₁ hl
    have p := w593282 K μ hF d
    have t₁ := v685860 K μ t'
    have q₁ := w427383 K μ hq
    have a := w317680 K (w801414 K t₁ p q₁)
    exact a
theorem w231042 (t : w568236 Γ ι) (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hP : w309431 Γ P) (hA : w727035 Γ A) (hF : w727035 Γ F) :
    w418122 Γ fun a => w355143 (P a) (A a) (F a) := by
  refine w248713 K t (Φ := fun a z => ∀ c q, w143419 (P a) (A a) z c q → w345090 (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := v685860 K m₁ t'
  refine w405410 K y₁ (Φ := fun u c => ∀ q, w143419 (P (σ₁ u)) (A (σ₁ u)) (z u) c q → w345090 (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := v685860 K m₂ y₁
  refine w248713 K y₂ (Φ := fun u q => w143419 (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → w345090 (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := v879687 K m₂ m₃
  have M := v879687 K m₁ M₂
  have t₁ := v685860 K M t
  have t₂ := v685860 K M t'
  have t₃ := v685860 K M t''
  have P₁ := w978985 K M hP
  have A₁ := w561526 K M hA
  have F₁ := w561526 K M hF
  have z₁ := w427383 K M₂ hz
  have c₁ := w479058 K m₃ hc
  have a1 := w704406 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := w449150 K t₂ t₃ F₁ c₁ hq
  have a := v825352 K a1 a2
  exact a
theorem w296378 (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hF : w727035 Γ F) (hc : w063846 Γ c) (hq : w295602 Γ q) (hw : w295602 Γ w) :
    w418122 Γ fun a => w255866 (F a) (c a) (q a) (w a) :=
  w405410 K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := w479058 K μ hc
    have d := v159405 K c₁ hl
    have p := w593282 K μ hF d
    have t₁ := v685860 K μ t'
    have s := w642934 K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := v879687 K μ μ'
      have t₂ := v685860 K M t'
      have p₂ := w978985 K μ' p
      have p₃ := w113901 K t₂ p₂ hi
      have q₂ := w427383 K M hq
      have e₁ := w002448 K M hw hi
      have a := w716089 K e₁ (w801414 K t₂ p₃ q₂)
      exact a
    have a := w317680 K s
    exact a
theorem w385291 (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hn : w417231 Γ n) (hF : w727035 Γ F) (hc : w063846 Γ c) (hq : w295602 Γ q) :
    w418122 Γ fun a => w229600 (F a) (n a) (c a) (q a) := by
  have y := w793956 K t' hn
  refine w031658 K y (Φ := fun a J => ∀ w : κ a → ℂ, w255866 (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J w513829 => ?_
  have y₁ := v685860 K μ t'
  refine w248713 K y₁ (Φ := fun u w => w255866 (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := v879687 K μ μ'
  have t₂ := v685860 K M t'
  have t₃ := v685860 K M t''
  have F₁ := w561526 K M hF
  have c₁ := w479058 K M hc
  have q₁ := w427383 K M hq
  have J₁ := w479058 K μ' w513829
  have n₁ := w869698 K (w408590 K M hn)
  have a1 := w296378 K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := w405410 K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := w479058 K m J₁
    have d := w607872 K J₂ hj
    have a := w317680 K (w002448 K m hw d)
    exact a
  have a3 := w215320 K t₂ hw
  have a := v825352 K a1 (v825352 K a2 a3)
  exact a
theorem w933930 (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hn : w417231 Γ n) (hF : w727035 Γ F) : w418122 Γ fun a => w886707 (F a) (n a) := by
  refine w405410 K t' (Φ := fun a c => ∀ q, w345090 (F a) c q → w229600 (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := v685860 K μ t'
  refine w248713 K y (Φ := fun u q => w345090 (F (σ u)) (c u) q → w229600 (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := v879687 K μ μ'
  have t₂ := v685860 K M t'
  have t₃ := v685860 K M t''
  have F₁ := w561526 K M hF
  have c₁ := w479058 K μ' hc
  have n₁ := w408590 K M hn
  have a1 := w449150 K t₂ t₃ F₁ c₁ hq
  have a2 := w385291 K t₂ t₃ n₁ F₁ c₁ hq
  have a := v825352 K a1 a2
  exact a
theorem w058415 (t : w568236 Γ ι) (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hb : w417231 Γ b) (hn : w417231 Γ n) (hP : w309431 Γ P) (hA : w727035 Γ A) (hc : w063846 Γ c) :
    w418122 Γ fun a => w141886 (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := w465199 K t
  have p := w785533 K t' t''
  have a1 := w546448 K t' o hb (Φ := fun a Q => w588463 (P a) (A a) Q (c a) ∧ w678882 (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := v685860 K μ t
    have t₂ := v685860 K μ t'
    have P₁ := w978985 K μ hP
    have A₁ := w561526 K μ hA
    have c₁ := w479058 K μ hc
    have w747348 := w801616 K t₁ t₂ P₁ A₁ hQ c₁
    have w583709 := w470505 K t₁ t₂ P₁ A₁ hQ c₁
    have a := w464246 K w747348 w583709
    exact a
  have a2 := w546448 K t' p hb (Φ := fun a F => w355143 (P a) (A a) F ∧ w886707 F (n a)) fun Δ σ μ F hF => by
    have t₁ := v685860 K μ t
    have t₂ := v685860 K μ t'
    have t₃ := v685860 K μ t''
    have P₁ := w978985 K μ hP
    have A₁ := w561526 K μ hA
    have n₁ := w408590 K μ hn
    have w747348 := w231042 K t₁ t₂ t₃ P₁ A₁ hF
    have w583709 := w933930 K t₂ t₃ n₁ hF
    have a := w464246 K w747348 w583709
    exact a
  have a := w464246 K a1 a2
  exact a
theorem w558396 (t : w568236 Γ ι) (t' : w568236 Γ κ) (t'' : w568236 Γ ν) (hb : w417231 Γ b) (hn : w417231 Γ n) (hP : w309431 Γ P) (hc : w063846 Γ c) :
    w418122 Γ fun a => w506625 (P a) (ν a) (b a) (n a) (c a) :=
  w546448 K t t' hb (Φ := fun a A => w141886 (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := v685860 K μ t
    have t₂ := v685860 K μ t'
    have t₃ := v685860 K μ t''
    have b₁ := w408590 K μ hb
    have n₁ := w408590 K μ hn
    have P₁ := w978985 K μ hP
    have c₁ := w479058 K μ hc
    have a := w058415 K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end w258468.w623318

open w419881.w688233 w341306.w618655.w963808 in
theorem w258468.w623318.w980327 (K : w419881.w688233.w032377) : w258468.w828453 := by
  intro Γ b n P hb hn hP
  have t := v688623 K hn
  have a1 := ((K.w455305 Γ _ t).2 P hP).2.2
  have a2 := w111197 K hb (Φ := fun a M => w258468.w623318.w506625 (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := v685860 K μ t
    have t₂ := v688623 K hM
    have b₁ := w408590 K μ hb
    have t₃ := w869698 K b₁
    have n₁ := w408590 K μ hn
    have P₁ := w978985 K μ hP
    have z : w063846 Δ fun u => (0 : Fin (M u + 1)) := (w899587 K).2 (w220534 0)
    have a := w258468.w623318.w558396 K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := v825352 K a1 (v694194 a2 fun a => w258468.w623318.w625997 (b a) (n a) (P a))
  exact a
