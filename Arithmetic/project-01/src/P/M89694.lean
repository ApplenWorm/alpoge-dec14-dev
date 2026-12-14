import P.M91800
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w675311.E
open MvPolynomial w419881.w688233 w341306.w618655.w963808
namespace w710869

structure w802580 (Γ : w632472) (J : Γ.α → Type) [∀ a, w707904 (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → v288669 (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : w568236 Γ J
  hN : w417231 Γ N
  hG : w727035 Γ G
  w512847 : w117227 Γ Z
  he : w417231 Γ e
def w151962 {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → v288669 N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → v288669 N ℂ) : Prop :=
  (∀ u, w231743 Z e (h u) ∧ ∀ j, v251885 Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, v251885 Z e G (X l ^ k - ∑ u, h u * v015178 G u.1 u.2)

variable {Γ Δ : w632472} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → v288669 (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, v288669 (N a) ℂ} {l : ∀ a, Fin (N a)} (K : w032377) (P : w813794) (M : w484239) (D : w802580 Γ J N G Z e)
include K D in
theorem w072967 (μ : v838904 Γ Δ σ) : w802580 Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(v685860 K μ D.t :), (w408590 K μ D.hN :), (w561526 K μ D.hG :), (w018323 K μ D.w512847 :), (w408590 K μ D.he :)⟩
include M D in
theorem w899680 (hf : w309431 Γ f) : w418122 Γ fun a => v251885 (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.w512847 D.he hf
include K P M D
theorem w382447 (hf : w309431 Γ f) : w418122 Γ fun a => w231743 (Z a) (e a) (f a) := ((M.1 Γ _ (w869698 K D.hN)).2 Z f e D.w512847 hf D.he).2.1
theorem w118301 (hf : w309431 Γ f) (hb : w417231 Γ b) : w418122 Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (w869698 K D.hN)).2 Z f b D.w512847 hf hb).2.2.1
theorem w787023 (hl : w063846 Γ l) {Φ : ∀ a, v288669 (N a) ℂ → v288669 (N a) ℂ}
    (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ q : ∀ z, v288669 (N (σ z)) ℂ, w309431 Δ q → w309431 Δ fun z => Φ (σ z) (q z)) :
    w418122 Γ fun a => ∃ k ≤ e a, v251885 (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  w111197 K D.he (Φ := fun a k => v251885 (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := w072967 K D μ
    have t := w869698 K D'.hN
    have l' := w479058 K μ hl
    have x := w390154 P t (w130748 P t l') hk
    have y := h Δ σ μ _ x
    have a := w899680 M D' y
    exact a
theorem w726477 (hc : w417231 Γ c) (hl : w063846 Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → v288669 (N a) ℂ} (hh : w727035 Γ h) :
    w418122 Γ fun a => w151962 (Z a) (e a) (G a) (l a) (h a) := by
  have t := w869698 K D.hN
  have y := w785533 K (w793956 K D.t hc) (w793956 K t hc)
  have a1 : w418122 Γ fun a => ∀ v, w231743 (Z a) (e a) (h a v) ∧ ∀ j, v251885 (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    w405410 K y (Φ := fun a v => w231743 (Z a) (e a) (h a v) ∧ ∀ j, v251885 (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v w573381 => by
      have D' := w072967 K D μ
      have d := (w718701 K).1 w573381
      have h₁ := w616971 K μ hh w573381
      have c₁ := w408590 K μ hc
      have g₁ := w112039 K D'.hG d.1
      have E : w802580 Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(w869698 K c₁ :), D'.hN, (g₁ :), D'.w512847, D'.he⟩
      have w747348 := w382447 K P M D' h₁
      have w583709 : w418122 Δ fun z => ∀ j, v251885 (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        w405410 K D'.t (Φ := fun z j => v251885 (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := w072967 K E μ'
          have t₂ := w869698 K E'.hN
          have h₂ := w978985 K μ' h₁
          have g₂ := w616971 K μ' D'.hG hj
          have m := w509097 P t₂ h₂ g₂
          have a := w899680 M E' m
          exact a
      have a := w464246 K w747348 w583709
      exact a
  have sg : w727035 Γ fun a => w939442 (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : w727035 Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * v015178 (G a) v.1 v.2 :=
    w929688 K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * v015178 (G a) v.1 v.2) fun Δ σ μ v w573381 => by
      have t₂ := v685860 K μ t
      have h₁ := w616971 K μ hh w573381
      have i := w981155 K (J' := fun z => J (σ z)) w573381
      have s := w616971 K μ sg i
      have a := w509097 P t₂ h₁ s
      exact a
  have s := w008750 P t y A
  have a2 := w787023 K P M D hl (Φ := fun a q => q - ∑ v, h a v * v015178 (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := v685860 K μ t
    have s₂ := w978985 K μ s
    have a := w685068 P t₂ hq s₂
    exact a
  have a := w464246 K a1 a2
  exact a
theorem w987777 (hc : w417231 Γ c) (hl : w063846 Γ l) : w418122 Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → v288669 (N a) ℂ, w151962 (Z a) (e a) (G a) (l a) h := by
  have y := w785533 K (w793956 K D.t hc) (w793956 K (w869698 K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => w151962 (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := w072967 K D μ
    have c' := w408590 K μ hc
    have l' := w479058 K μ hl
    have a := w726477 K P M D' c' l' hq
    exact a
  exact v694194 a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : w417231 Γ n) (hu : w417231 Γ u) (w681963 : w417231 Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → v288669 (N a) ℂ} (hγ : w727035 Γ γ)
include hn hu w681963 hγ
theorem w241886 (hc : w417231 Γ c) (hl : w063846 Γ l) : w418122 Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    v251885 (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := w869698 K D.hN
  have y₁ := w785533 K (w793956 K D.t hc) (w793956 K t hc)
  have y₂ := w793956 K t (w579685 hn)
  have y₃ := w785533 K t (w793956 K y₂ hu)
  have y := w785533 K (w785533 K y₁ y₂) (w785533 K y₃ y₃)
  have a := w405410 K y (Φ := fun a q => ∃ k ≤ e a, v251885 (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := w072967 K D μ
    have d := (w718701 K).1 hq
    have d₁ := (w718701 K).1 d.1
    have d₂ := (w718701 K).1 d.2
    have d₃ := (w718701 K).1 d₁.1
    have t' := v685860 K μ t
    have c' := w408590 K μ hc
    have n' := w408590 K μ hn
    have u' := w408590 K μ hu
    have e₁ := w408590 K μ w681963
    have l' := w479058 K μ hl
    have γ' := w561526 K μ hγ
    have g := w112039 K D'.hG d₃.1
    have r := w678116 K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := w787023 K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := v685860 K μ' t'
      have r₂ := w978985 K μ' r
      have a := w509097 P t₂ hp r₂
      exact a
    exact a
  exact v694194 a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem w922082 (hb : w417231 Γ b) : w418122 Γ fun a => w535378 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := w869698 K D.hN
  have y := w785533 K t (w793956 K (w793956 K t (w579685 hn)) hu)
  have hc := w920965 K D.hN (w579685 hn)
  have hd := w579996 K (w579996 K w681963 (w308777 K hu (w579685 hn))) hb
  have a1 : w418122 Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ w231743 (Z a) (e a) (γ a v) :=
    w405410 K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ w231743 (Z a) (e a) (γ a v)) fun Δ σ μ v w573381 => by
      have D' := w072967 K D μ
      have g := w616971 K μ hγ w573381
      have d := w408590 K μ hd
      have a := w464246 K (w118301 K P M D' g d) (w382447 K P M D' g)
      exact a
  have el := w651459 P t D.t D.hG hγ
  have E : w802580 Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(w942729 K D.t y :), D.hN, (el :), D.w512847, D.he⟩
  have a2 := w405410 K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → v288669 (N a) ℂ, w151962 (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, v251885 (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        v251885 (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := w072967 K D μ
    have E' := w072967 K E μ
    have c' := w408590 K μ hc
    have n' := w408590 K μ hn
    have u' := w408590 K μ hu
    have e₁ := w408590 K μ w681963
    have γ' := w561526 K μ hγ
    have w747348 := w987777 K P M D' c' hl
    have w583709 := w787023 K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have w462446 := w241886 K P M D' n' u' e₁ γ' c' hl
    have a := w464246 K w747348 (w464246 K w583709 w462446)
    exact a
  exact v694194 (w464246 K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end w710869
open w710869

theorem w366184 : w806945 → w484239 → w813794 → w716109 := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' w512847 hn hu hb he w681963
  have K := f.tow032377
  have D : w802580 Γ J N G Z e := ⟨t, hN, hG, w512847, he⟩
  have y := w785533 K (w869698 K hN) (w793956 K (w793956 K (w869698 K hN) (w579685 hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => w535378 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := w072967 K D μ
    have n' := w408590 K μ hn
    have u' := w408590 K μ hu
    have b' := w408590 K μ hb
    have e₁ := w408590 K μ w681963
    have a := w922082 K P M D' n' u' e₁ hq b'
    exact a
  exact v694194 a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end w675311.E
