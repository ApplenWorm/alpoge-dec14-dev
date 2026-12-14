module
public import P.M92860
public import P.M00621

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w865716.w667124
open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

namespace w442095

abbrev w665555 : Type :=
  ((k : Fin G.n) → w778835 D (G.w990750 k)) × w778835 D G.B₀ × w778835 D G.w005243 × (Fin G.N → w778835 D G.w005243 × w778835 D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : w665555 G →+ w778835 D (G.w990750 k) × w502714 G k × w884313 G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w797799 (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, w085608, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then w085608 ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have w713276 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne w713276, a.2]
  · funext a
    have w713276 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne w713276, h2, a.2]

theorem w790065 {a : ℕ} (ha : a < G.n) : w369767 (G.X a) := by
  let f : w665555 G →+ w778835 D (G.w990750 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.w405995.comp (w904530 f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → w778835 D (G.w990750 k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem w706261 : w369767 G.R := by
  let f : w665555 G →+ w778835 D G.w005243 :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.w405995.comp (w904530 f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem w724983 {k j : ℕ} (h : j < k) : G.w299127 k j = fun ω => w136914 b (G.X j ω) := by
  rw [w865716.w299127, if_pos h]

theorem w030745 {k j : ℕ} (h : ¬ j < k) : G.w299127 k j = G.w641148 j := by
  rw [w865716.w299127, if_neg h]

theorem w053937 (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.w143513 c₀ k j = fun ω => w136914 b (G.X j ω) := by
  rw [w865716.w143513, if_pos h]

theorem w931669 (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.w143513 c₀ k j = G.small (G.w603930 c₀) j := by
  rw [w865716.w143513, if_neg h, if_neg h']

theorem w471260 (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.w143513 c₀ k G.n = fun ω => w136914 b (G.R ω) := by
  rw [w865716.w143513, if_neg h, if_pos rfl]

theorem w084345 {k : ℕ} (a : Fin k) : w038799 G k (.inl a) = G.X a := by
  funext ω
  show w909024 b (G.w990750 a) (G.w299127 k a ω) = G.X a ω
  rw [w724983 G a.2]
  exact w147857 b _

theorem w154518 (c₀ : ℤ) {k : ℕ} (a : Fin k) : w947571 G c₀ k (.inl a) = G.X a := by
  funext ω
  show w909024 b (G.w990750 a) (G.w143513 c₀ k a ω) = G.X a ω
  rw [w053937 G c₀ a.2]
  exact w147857 b _

theorem w535719 {Γ : Type} {q : ℕ} {V : w131897 → 𝓞 L} {Z : w131897 → Γ} (h : w704569 V Z) :
    w704569 (fun ω => w909024 b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem w955189 {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : w131897 → 𝓞 L}
    (hV : w369767 (fun ω => w909024 b q (V ω))) : w369767 (fun ω => w909024 b q' (V ω)) := by
  subst h
  exact hV

theorem w762677 {q q' : ℕ} (h : q = q') (t : 𝓞 L) : w136914 b (w909024 b q t) = w136914 b (w909024 b q' t) := by
  subst h
  rfl

theorem w291161 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    w704569 (G.w299127 k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [w030745 G (by omega)]
  intro ω ω' e
  refine G.w148365 (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem w772158 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    w704569 (G.w143513 c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, w471260 G c₀ (by omega)]
    intro ω ω' e
    show w136914 b (G.R ω) = w136914 b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [w931669 G c₀ (by omega) ht]
    intro ω ω' e
    refine G.w162941 c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem w280309 : 0 < G.S * G.u * G.B₀ * G.w005243 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.w892916)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem w494554 (i : ℕ) : G.w990750 i ≤ G.S * G.u * G.B₀ * G.w005243 := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.w005243
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem w913084 : G.B₀ * G.w005243 ≤ G.S * G.u * G.B₀ * G.w005243 := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.w005243 = 1 * 1 * G.B₀ * G.w005243 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem w902819 (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → w778835 D (G.w990750 a.1)) ≤
      (G.S * G.u * G.B₀ * G.w005243) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (w778835 D (G.w990750 a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.w005243) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (w494554 G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem w741048 :
    Fintype.card (w778835 D G.B₀) * Fintype.card (w778835 D G.w005243) ≤ (G.S * G.u * G.B₀ * G.w005243) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (w913084 G) _

end w442095

theorem w044136 {k : ℕ} (hk : k < G.n) : w369767 (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.w405995.comp (w904530 (w442095.proj G k hk) (w442095.w797799 G k hk))

theorem w485774 {k : ℕ} (hk : k < G.n) (a : Fin k) : w704569 (w038799 G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [w442095.w084345]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem w999977 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    w704569 (w947571 G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [w442095.w154518]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem w772145 {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : w704569 (w038799 G k (.inr j)) (high G k) := by
  unfold w038799
  exact w442095.w535719 (w442095.w291161 G hk j)

theorem w449903 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    w704569 (w947571 G c₀ k (.inr j)) (high G k) := by
  unfold w947571
  exact w442095.w535719 (w442095.w772158 G c₀ hk j)

theorem w773167 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : w369767 (w038799 G k γ) := by
  rcases γ with a | j
  · rw [w442095.w084345]
    exact w442095.w790065 G (by have := a.2; omega)
  · have hj := j.2
    show w369767 (fun ω => w909024 b (G.M (k + 1 + j)) (G.w299127 k (k + 1 + j) ω))
    rw [w442095.w030745 G (by omega)]
    exact G.w792467 (by omega)

theorem w191441 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    w369767 (w947571 G c₀ k γ) := by
  rcases γ with a | j
  · rw [w442095.w154518]
    exact w442095.w790065 G (by have := a.2; omega)
  · have hj := j.2
    unfold w947571
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine w442095.w955189 (q := G.w990750 (k + 1 + j)) (by simp [w786284, v498322, ht]) ?_
      show w369767 (fun ω => w909024 b (G.w990750 (k + 1 + j)) (G.w143513 c₀ k (k + 1 + j) ω))
      rw [w442095.w931669 G c₀ (by omega) (by omega)]
      exact G.w125368 hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine w442095.w955189 (q :=           G.w005243) (by simp [w786284, v498322, ht]) ?_
      show w369767 (fun ω => w909024 b G.w005243 (G.w143513 c₀ k (k + 1 + j) ω))
      rw [hn, w442095.w471260 G c₀ (by       omega)]
      simp only [w147857]
      exact w442095.w706261 G

theorem w935623 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => w136914 b (w038799 G k γ ω)) = G.w299127 k (v498322 G k γ) := by
  rcases γ with a | j
  · funext ω
    show w136914 b (w909024 b (G.w990750 a) (G.w299127 k a ω)) = G.w299127 k a ω
    rw [w442095.w724983 G a.2]
    exact congrArg (w136914 b) (w147857 b _)
  · have hj := j.2
    show (fun ω => w136914 b (w909024 b (G.M (k + 1 + j)) (G.w299127 k (k + 1 + j) ω))) = G.w299127 k (k + 1 + j)
    rw [w442095.w030745 G (by omega)]
    exact G.w058114 (by omega)

theorem w920887 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => w136914 b (w947571 G c₀ k γ ω)) = G.w143513 c₀ k (v498322 G k γ) := by
  rcases γ with a | j
  · funext ω
    show w136914 b (w909024 b (G.w990750 a) (G.w143513 c₀ k a ω)) = G.w143513 c₀ k a ω
    rw [w442095.w053937 G c₀ a.2]
    exact congrArg (w136914 b) (w147857 b _)
  · have hj := j.2
    funext ω
    show w136914 b (w909024 b (w786284 G k (.inr j)) (G.w143513 c₀ k (k + 1 + j) ω)) = G.w143513 c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [w442095.w762677 (q' := G.w990750 (k + 1 + j)) (by simp [w786284, ht]),
        w442095.w931669 G c₀ (by omega) (by omega)]
      exact congrFun (G.w554645 hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [w442095.w762677 (q' := G.w005243)  (by simp [w786284, ht]), hn,
        w442095.w471260 G c₀ (by omega)]
      exact congrArg (w136914 b) (w147857 b (G.R ω))

theorem w060026 (k : ℕ) :
    Fintype.card (w502714 G k) ≤ (G.S * G.u * G.B₀ * G.w005243) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (w442095.w902819 G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (w442095.w280309 G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem w605858 (k : ℕ) :
    Fintype.card (w884313 G k) ≤ (G.S * G.u * G.B₀ * G.w005243) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := w442095.w902819 G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.w005243) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.w005243) ^ Fintype.card D := Nat.mul_le_mul hA (w442095.w741048 G)
    _ = (G.S * G.u * G.B₀ * G.w005243) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (w442095.w280309 G) (Nat.mul_le_mul_left _ (by omega))

end w883580.Field.w865716.w667124
