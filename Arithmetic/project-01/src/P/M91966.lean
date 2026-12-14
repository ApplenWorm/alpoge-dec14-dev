import P.M96957
import P.M16805
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w341306.w618655.w963808
open MvPolynomial w419881.w688233
variable {Γ Δ : w632472} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, w707904 (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def w719592 (Γ : w632472) {ι : Γ.α → Type} [∀ a, w707904 (ι a)] (c : ∀ a, ι a → ℤ) : Prop := w295602 Γ fun a i => (c a i : ℂ)
def w495851 (Γ : w632472) {ι : Γ.α → Type} [∀ a, w707904 (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := w309431 Γ fun a => w684624 (P a)
theorem w789581 (h : w193074 Γ F) (e : ∀ a, F a = G a) : w193074 Γ G := (_root_.funext e : F = G) ▸ h
theorem w464025 {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : w309431 Γ A) (e : ∀ a, A a = B a) : w309431 Γ B := (_root_.funext e : A = B) ▸ h
variable (K : w419881.w688233.w032377)
include K
theorem w411305 (h : w193074 Γ F) (h' : w193074 Γ G) : w193074 Γ fun a => F a + G a := (K.w780666.1 Γ F G h h').2.1
theorem w582824 : w193074 Γ fun _ => (1 : ℂ) := w789581 (K.w780666.2.1 Γ (fun _ => 1) (w685942 (1 : ℤ))) fun _ => Int.cast_one
theorem w158654 {i j : ∀ a, ι a} (h : w063846 Γ i) (h' : w063846 Γ j) : w418122 Γ fun a => i a = j a :=
  K.w710044.2.1 Γ _ (((K.w698839 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem w960033 : w063846 Γ fun a => (none : Option (ι a)) := (K.w698839 Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem w853378 {i : ∀ a, ι a} (h : w063846 Γ i) : w063846 Γ fun a => some (i a) := ((K.w698839 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem w719370 {i : ∀ a, ι a} (h : w063846 Γ i) (h' : w417231 Γ n) : w193074 Γ fun a => ((w833574 (n a) (i a) : ℤ) : ℂ) :=
  K.w780666.2.1 Γ _ (((K.w698839 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem w588476 (h' : w417231 Γ n) : w719592 Γ fun a (i : ι a) => w833574 (n a) i :=
  w574786 K (x := fun a (i : ι a) => ((w833574 (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (w719370 K hi (w408590 K m h') :)
theorem w793432 (m : v838904 Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : w495851 Γ P) : w495851 Δ fun c => P (σ c) := by
  unfold w495851 at h ⊢
  exact (w978985 K m h :)
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w880811 (hn : w417231 Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, w719592 Δ c → w418122 Δ fun b => Φ (σ b) (c b)) :
    w418122 Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := w945577 K (Γ := Γ) (ι := fun _ => ℕ)
  have z := w588476 K (Γ := Γ.w899098 fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.w899098 fun _ => ℕ) Sigma.fst (m768693 K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem w077763 (hn : w417231 Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : w295602 Γ c) : w309431 Γ fun a => v752736 (c a) := ((K.w455305 Γ ι t).1 n hn).2.1 c h
theorem w732068 (hn : w417231 Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : w719592 Γ c) : w495851 Γ fun a => v116123 (c a) :=
  w464025 (w077763 K t hn (c := fun a w => (c a w : ℂ)) h) fun a => w226084 (c a)
theorem w965849 (hb : w417231 Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, w495851 Δ P → w418122 Δ fun c => Φ (σ c) (P c)) : w418122 Γ fun a => ∃ P, w689164 (b a) P ∧ Φ a P := by
  have y := w793956 K (w465199 K t) hb
  refine v694194 (w880811 K y hb (Φ := fun a c => Φ a (v116123 c)) fun Δ σ m c hc => ?_) fun a => w564597 (Φ a)
  have t' := v685860 K m t
  have b' := w408590 K m hb
  have p := w732068 K t' b' hc
  exact h Δ σ m _ p
theorem w801414 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : w309431 Γ A) (hx : w295602 Γ x) : w193074 Γ fun a => eval (x a) (A a) :=
  (K.w780666.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem w113901 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : w309431 Γ A) {i : ∀ a, ι a} (hi : w063846 Γ i) : w309431 Γ fun a => pderiv (i a) (A a) := ((K.w455305 Γ ι t).2 A h).1 i hi
theorem w876714 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : w495851 Γ P) (hx : w295602 Γ x) : w193074 Γ fun a => aeval (x a) (P a) :=
  w789581 (w801414 K t (A := fun a => w684624 (P a)) h hx) fun a => w175675 (x a) (P a)
theorem w187389 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : w495851 Γ P) {i : ∀ a, ι a} (hi : w063846 Γ i) : w495851 Γ fun a => pderiv (i a) (P a) :=
  w464025 (w113901 K t (A := fun a => w684624 (P a)) h hi) fun a => w293491 (i a) (P a)
theorem w301031 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : w309431 Γ A) (h' : w193074 Γ F) : w418122 Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.w455305 Γ ι t).2 A h).2.1
  have v : w295602 Γ fun a (_ : Unit) => F a := (v401834 K (m768693 K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (w470490 K (v482476 K) s v :)
theorem w970072 (h : w193074 Γ F) (hx : w295602 Γ x) : w295602 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : w295602 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.w780666.2.2.2 Γ ι t x hx).2.2.1
  refine w574786 K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := v401834 K m h
  have a2 := w002448 K m v ho
  have a3 := w158654 K ho (w960033 K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine w789581 ((K.w780666.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem w249102 (hb : w417231 Γ b) (hy : w295602 Γ y) (h : w193074 Γ F) : w418122 Γ fun a => Val (b a) (y a) (F a) :=
  w965849 K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := v685860 K m t
    have y' := w427383 K m hy
    have a1 := w876714 K t' hP y'
    have a2 := v401834 K m h
    exact (w465306 K a1 a2 :)
theorem w606920 (hb : w417231 Γ b) (hy : w295602 Γ y) (h : w193074 Γ F) : w418122 Γ fun a => w787591 (b a) (y a) (F a) :=
  w580957 K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := v685860 K m t
    have b' := w408590 K m hb
    have y' := w427383 K m hy
    have f := w716089 K hs (v401834 K m h)
    have a := w464246 K (o153732 K (w317680 K hs)) (w464246 K (w249102 K t' b' y' hs) (w249102 K t' b' y' f))
    exact a
theorem w362915 (hb : w417231 Γ b) (hy : w295602 Γ y) (h : w193074 Γ F) : w418122 Γ fun a => w851393 (b a) (y a) (F a) :=
  w746138 K (w869698 K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := w408590 K m hb
    have f := w869698 K b'
    have a1 := o153732 K (w215320 K f hc)
    have a2 : w418122 Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      w405410 K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := v879687 K m m'
        have t₂ := v685860 K M t
        have b₂ := w408590 K M hb
        have y₂ := w427383 K M hy
        have c₂ := w002448 K m' hc hk
        exact (w249102 K t₂ b₂ y₂ c₂ :)
    have a3 : w193074 Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      w642934 K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := v879687 K m m'
        have c₂ := w002448 K m' hc hk
        have k' : w417231 Θ fun z => (k z).1 := (w899587 K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := v401834 K M h
        exact (w716089 K c₂ (w829698 K f₂ k') :)
    have a := w464246 K a1 (w464246 K a2 (w317680 K a3))
    exact a
theorem w547878 (hb : w417231 Γ b) (hy : w295602 Γ y) : w418122 Γ fun a => v810589 (b a) (y a) := by
  refine v694194 (o153732 K (w965849 K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => w338231 (b a) (y a)
  have t' := v685860 K m t
  have y' := w427383 K m hy
  have a1 := w317680 K (w876714 K t' hP y')
  have a2 : w418122 Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    w248713 K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := v685860 K m' t'
      have P₂ := w793432 K m' hP
      exact (w317680 K (w876714 K t₂ P₂ hx) :)
  exact (w464246 K a1 (o153732 K a2) :)
theorem w718318 (hb : w417231 Γ b) (hy : w295602 Γ y) (h : w193074 Γ F) (hx : w295602 Γ x) : w418122 Γ fun a => v375591 (b a) (y a) (F a) (x a) := by
  have o := w465199 K t
  have e := w970072 K t h hy
  obtain ⟨z, hz, w337609⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, w295602 Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine v694194 (w965849 K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [w337609]; exact Iff.rfl
  have t' := v685860 K m t
  have o' := w465199 K t'
  have z' := w427383 K m hz
  have a1 := w317680 K (w876714 K o' hR z')
  have d := w876714 K o' (w187389 K o' hR (w960033 K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : w418122 Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    w405410 K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := v879687 K m m'
      have o₂ := v685860 K M o
      have z₂ := w427383 K M hz
      have R₂ := w793432 K m' hR
      have s := w853378 K hi
      have w747348 := w876714 K o₂ (w187389 K o₂ R₂ s) z₂
      have w583709 := w002448 K M hx hi
      have w462446 := v401834 K m' d
      exact (w317680 K (w411305 K w747348 (w716089 K w583709 w462446)) :)
  have a := w464246 K a1 (w464246 K (o153732 K (w317680 K d)) a3)
  exact a
end w341306.w618655.w963808

namespace w341306.w618655.w963808
open MvPolynomial w419881.w688233
variable (K : w419881.w688233.w032377) {Γ : w632472} {n : Γ.α → ℕ} (hn : w417231 Γ n)
include K hn

theorem w917121 {d N : Γ.α → ℕ} (hd : w417231 Γ d) {y : ∀ a, w529675 (n a) (d a) (N a) → ℂ} (hy : w295602 Γ y) : w309431 Γ fun a => w596710 (y a) := by
  refine ⟨⟨d, hd, fun a => w643380 (y a)⟩, ?_⟩
  have m := v481252 K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := v685860 K m (w869698 K hn)
  have d' := w408590 K m hd
  have c := w427383 K m (w161593 K hy)
  have x := w340883 K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := w434989 K f d' x c
  exact w789581 a fun z => w963992 (y z.1) z.2

theorem w367230 {d N : Γ.α → ℕ} (hd : w417231 Γ d) (hN : w417231 Γ N) {y : ∀ a, w529675 (n a) (d a) (N a) → ℂ} (hy : w295602 Γ y) : w418122 Γ fun a => w418408 (y a) := by
  have f := w869698 K hn
  have p := w917121 K hn hd hy
  have r := v958399 K hy
  refine v694194 (w405410 K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (v752736 fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (w596710 (y a))))
    fun Δ σ m i hi => ?_) fun a => w923645 (y a)
  have f₁ := v685860 K m f
  refine w248713 K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (v752736 fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (w596710 (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := v879687 K m m'
  have f₂ := v685860 K M f
  have i₂ := w479058 K m' hi
  have N₂ := w408590 K M hN
  have a1 := w829698 K (w820234 K hx i₂) N₂
  have a2 : w193074 Θ fun c => ∑ j, eval (x c) (v752736 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (w596710 (y (σ (τ c))))) :=
    w642934 K f₂ (Φ := fun c j => eval (x c) (v752736 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (w596710 (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := v879687 K M m''
        have f₃ := v685860 K M' f
        have N₃ := w408590 K M' hN
        have x₃ := w427383 K m'' hx
        have i₃ := w479058 K m'' i₂
        have r₃ := w427383 K M' r
        have p₃ := w978985 K M' p
        have q := v159405 K i₃ hj
        have c := w660913 K r₃ q
        have w747348 := w801414 K f₃ (w077763 K f₃ N₃ c) x₃
        have w583709 := w801414 K f₃ (w113901 K f₃ p₃ hj) x₃
        exact (w716089 K w747348 w583709 :)
  exact (w465306 K a1 a2 :)

theorem w132947 {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : w892880 Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : w309431 Γ F) :
    w309431 Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := w869698 K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (w861483 _ _).trans (h a)⟩, ?_⟩
  have m := v481252 K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := v685860 K m f
  have g₁ := w843459 K m hg
  have F₁ := w978985 K m hF
  have x := w340883 K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : w295602 (Γ.w427383 fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    w574786 K (Γ := Γ.w427383 fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := v685860 K m' f₁
      have r := w211175 K (w843459 K m' g₁) hi
      have x₂ := w427383 K m' x
      refine w642934 K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have w747348 := w002448 K m'' r hj
      have w583709 := w002448 K m'' x₂ hj
      exact (w716089 K w747348 w583709 :)
  have a := w801414 K f₁ F₁ v
  exact w789581 a fun z => w140134 (g z.1) (F z.1) z.2

theorem w865249 {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : w892880 Γ g) (hg' : w892880 Γ g') :
    w418122 Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := w869698 K hn
  refine w405410 K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := v685860 K m f
  refine w405410 K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := v879687 K m m'
  have f₂ := v685860 K M f
  have i₂ := w479058 K m' hi
  have e := w158654 K i₂ hk
  have s : w193074 Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    w642934 K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := v879687 K M m''
      have g₃ := w843459 K M' hg
      have g₄ := w843459 K M' hg'
      have i₃ := w479058 K m'' i₂
      have k₃ := w479058 K m'' hk
      have w747348 := w820234 K (w211175 K g₃ i₃) hj
      have w583709 := w820234 K (w211175 K g₄ hj) k₃
      exact (w716089 K w747348 w583709 :)
  have a := w464246 K (v825352 K e (w465306 K s (w582824 K))) (v825352 K (o153732 K e) (w317680 K s))
  exact a

theorem w748291 {ι : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, Fintype (ι a)] (t : w568236 Γ ι) {b p : Γ.α → ℕ} (hb : w417231 Γ b) (hp : w417231 Γ p) {y : ∀ a, ι a → ℂ} (hy : w295602 Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : w295602 Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : w309431 Γ F) :
    w418122 Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, w851393 (b a) (y a) (g i j)) ∧ ∀ α, w851393 (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := w869698 K hn
  refine v694194 (w994915 K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, w851393 (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → w851393 (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => w294367 (b a) (F a) (y a) (u a)
  have f₁ := v685860 K m f
  have n₁ := w408590 K m hn
  have F₁ := w978985 K m hF
  have s := w132947 K n₁ hg F₁
  have a2 : w418122 Δ fun c => ∀ i j, w851393 (b (σ c)) (y (σ c)) (g c i j) :=
    w405410 K f₁ (Φ := fun c i => ∀ j, w851393 (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := v879687 K m m'
      have f₂ := v685860 K M f
      have r := w211175 K (w843459 K m' hg) hi
      refine w405410 K f₂ (Φ := fun c j => w851393 (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := v879687 K M m''
      have t₃ := v685860 K M' t
      have b₃ := w408590 K M' hb
      have y₃ := w427383 K M' hy
      have v := w002448 K m'' r hj
      exact (w362915 K t₃ b₃ y₃ v :)
  have a3 : w418122 Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → w851393 (b (σ c)) (u (σ c)) v :=
    w229634 K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → w851393 (b (σ c)) (u (σ c)) v) fun Θ τ m' v w573381 => by
      have M := v879687 K m m'
      have f₂ := v685860 K M f
      have s₂ := w978985 K m' s
      have p₂ := v685860 K M (w869698 K hp)
      have b₂ := w408590 K M hb
      have w188269 := w427383 K M hu
      have w747348 := w301031 K f₂ s₂ w573381
      have w583709 := w362915 K p₂ b₂ w188269 w573381
      exact (v825352 K w747348 w583709 :)
  have w560602 := w464246 K a2 a3
  refine w994915 K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, w851393 (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → w851393 (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := w408590 K m' n₁
  have g₂ := w843459 K m' hg
  have w747348 := w865249 K n₂ g₂ hg'
  have w583709 := w590779 K m' w560602
  exact (w464246 K w747348 w583709 :)
end w341306.w618655.w963808

namespace w341306.w618655.w963808
open MvPolynomial w419881.w688233
theorem w087246 (K : w419881.w688233.w032377) : w348858 := fun _ _ _ _ t _ _ _ hb hy h => ⟨w249102 K t hb hy h, w606920 K t hb hy h, w362915 K t hb hy h⟩
theorem w105579 (K : w419881.w688233.w032377) : w066210 := fun _ _ _ _ t _ _ hb hy => ⟨w547878 K t hb hy, fun _ _ h hx => w718318 K t hb hy h hx⟩
theorem w343697 (K : w419881.w688233.w032377) : w876129 := by
  intro Γ n d N y hn hd hN hy
  have f := w869698 K hn
  have a := w942729 K (w793956 K f hd) (w785533 K (w785533 K f f) (w793956 K (w465199 K f) hN))
  exact ⟨a, w917121 K hn hd hy, w367230 K hn hd hN hy⟩
theorem w330112 (K : w419881.w688233.w032377) (fr : w730402) : w608951 := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold w808923
  refine w111197 K hb fun Δ σ m p hp => ?_
  have f := w869698 K hp
  refine w746138 K f fun Θ τ m' u hu => ?_
  have M := v879687 K m m'
  have t₂ := v685860 K M t
  have E₂ := w408590 K M hE
  have b₂ := w408590 K M hb
  have n₂ := w408590 K M hn
  have p₂ := w408590 K m' hp
  have y₂ := w427383 K M hy
  have F₂ := w978985 K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := w748291 K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (w464246 K a1 a2 :)
end w341306.w618655.w963808
