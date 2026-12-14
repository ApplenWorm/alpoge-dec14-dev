module
public import P.M37345
public import P.M76981

@[expose] public section

namespace w357961.v810778.w375491
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section

def w524161 (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def v775217 (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma w510797 (s : SignType) : w524161 (v775217 s 0) (v775217 s 1) = s := by
  cases s <;> simp [w524161, v775217]

section w686546
variable {J w253276 Q N : Type}

structure w590432 (role : Q × N → J ⊕ w253276) : Prop where
  w247121 : ∀ j, ∃ p, role p = .inl j
  w939384 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma w719887 [Fintype J] [Fintype w253276] [Fintype Q] [Fintype N] [Nonempty w253276] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card w253276 + n ≤ card N) : ∃ role : Q × N → J ⊕ w253276, w590432 role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (w253276 ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty w253276›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {w613442 Kv : Type} {role : Q × N → J ⊕ (w613442 → F)}

def v672741 (role : Q × N → J ⊕ (w613442 → F)) (tb : (w613442 → F) → Kv → F) (tag : J → w613442 → F) (val : J → Kv → F)
    (p : Q × N × (w613442 ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma w633018 [Fintype J] [Fintype Q] (h : w590432 role) (tb : (w613442 → F) → Kv → F) (tag : J → w613442 → F)
    (val : J → Kv → F) : ∏ q, v648205 (fun p => v672741 role tb tag val (q, p)) = ∏ j, v777704 (val j = tb (tag j)) := by
  simp only [v648205, w781523]
  refine w279204 ⟨fun hc j => ?_, fun w573381 q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.w247121 j
    obtain ⟨n', hn'⟩ := h.w939384 q (tag j)
    exact funext (by simpa [v672741, hn, hn'] using hc q n n' (fun k => by simp [v672741, hn, hn']))
  · have key : ∀ m, (fun k => v672741 role tb tag val (q, m, .inr k)) =
        tb fun k => v672741 role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [v672741, hr, w573381]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma w971820 {ι : Type} [Nonempty ι] (tb : (w613442 → F) → Kv → F) {tag : (ι → F) → J → w613442 → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, w843220 (tag · j k)) (h2 : ∀ j k, w843220 (val · j k)) (p : Q × N × (w613442 ⊕ Kv)) :
    w843220 fun x => v672741 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [v672741]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact w843220.const _
  · exact w843220.const _
end w686546

section w917848
variable {J w102026 w613442 : Type} [Fintype J] {i d : ℕ}

abbrev w013036 (J : Type) (i d : ℕ) := Unit ⊕ J × (w870640 i d ⊕ Fin 2)

def w021575 (u : w870640 i d ⊕ Fin 2 → F) : w654877 := w665339 (fun a => u (.inl a)) * (w524161 (u (.inr 0)) (u (.inr 1)) : w654877)

def w917848 (y : (J × w102026) ⊕ w013036 J i d → F) : w654877 :=
  v777704 (y (.inr (.inl ())) = 0) * ∏ j, w021575 fun a => y (.inr (.inr (j, a)))

lemma w616378 [V : Val] (hV : ∀ j ≤ i, V.v753664 j (w721243 d)) :
    w516496 (1 + card J * ((i + 1) * 1 + 1)) (w917848 (J := J) (w102026 := w102026) (i := i) (d := d)) := by
  have : Nonempty ((J × w102026) ⊕ w013036 J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, w516496 ((i + 1) * 1 + 1) fun y : (J × w102026) ⊕ w013036 J i d → F =>
      w021575 fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := w613196 (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      w516496.w939384 (ι := (J × w102026) ⊕ w013036 J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => w843220.v910903 _
    have h2 := w516496.val (w843220.v910903 (ι := (J × w102026) ⊕ w013036 J i d) (.inr (.inr (j, .inr 0))))
      (w843220.v910903 (.inr (.inr (j, .inr 1)))) (w843220.v910903 (.inr (.inr (j, .inr 1)))) fun a b _ => (w524161 a b : w654877)
    rw [Fintype.card_fin] at h1
    exact (w516496.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := w516496.v122109 (w843220.v910903 (ι := (J × w102026) ⊕ w013036 J i d) (.inr (.inl ()))) (w843220.v910903 (.inr (.inl ())))
    (w843220.v910903 (.inr (.inl ()))) fun a _ _ => a = 0
  exact (w516496.mul h0 (w613196 hw)).mono le_rfl fun y => rfl

lemma w551772 {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × w102026) ⊕ w013036 J i d → F) :
    w225675 D (w917848 y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact w545467.w186693 (w545467.w383682 (w849728.v777704 _))
    (w545467.w156575 fun j => w545467.w917396 (w910940 hD _) (w849728.coe _))

lemma w277093 (y : (J × w102026) ⊕ w013036 J i d → F) : w988864 0 (i + 1) (w917848 y) := by
  exact (w849728.v777704 _).f670928.mul (w988864.v227210 fun j _ => (w474602 _).mul (w849728.coe _).f670928)

def v079104 (e : w102026 ⊕ w870640 i d ↪ w613442) (y : (J × w102026) ⊕ w013036 J i d → F) (j : J) : w613442 → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def v513519 (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType) (t : w613442 → F) : Fin 2 → F :=
  v775217 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma w191380 (e : w102026 ⊕ w870640 i d ↪ w613442) (j : J) (k : w613442) : w843220 (v079104 e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [v079104, e.injective.extend_apply]
    rcases w with w | a
    · exact w843220.v910903 (Sum.inl (j, w))
    · exact w843220.v910903 (ι := (J × w102026) ⊕ w013036 J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × w102026) ⊕ w013036 J i d) := ⟨.inr (.inl ())⟩
    simp only [v079104, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact w843220.const 0

omit [Fintype J] in
lemma w197342 (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType)
    (y : (J × w102026) ⊕ w013036 J i d → F) (j : J) :
    v513519 e β (v079104 e y j) = v775217 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [v513519, v079104, e.injective.extend_apply]

lemma w860373 (β : (w870640 i d → F) → SignType) :
    ∑ u : w870640 i d ⊕ Fin 2 → F, w021575 u * v777704 ((fun k => u (.inr k)) = v775217 (β fun a => u (.inl a))) =
      ∑ φ, w665339 φ * (β φ : w654877) := by
  rw [w968454]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [w021575, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, w967944, w510797]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (w613442 → F)}

def w979313 (role : Q × N → J ⊕ (w613442 → F)) (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType)
    (y : (J × w102026) ⊕ w013036 J i d → F) : Q × N × (w613442 ⊕ Fin 2) → F :=
  v672741 role (v513519 e β) (v079104 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma w910552 (h : w590432 role) (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType) (x : J × w102026 → F) :
    ∑ u : w013036 J i d → F, w917848 (Sum.elim x u) * ∏ q, v648205 (fun p => w979313 role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, w665339 φ * (β (fun k => x (j, k)) φ : w654877) := by
  have hc : ∀ y : (J × w102026) ⊕ w013036 J i d → F, ∏ q, v648205 (fun p => w979313 role e β y (q, p)) =
      ∏ j, v777704 ((fun k => y (.inr (.inr (j, .inr k)))) =
        v775217 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [w979313]
    rw [w633018 h]
    simp only [w197342]
  let G : J → (w870640 i d ⊕ Fin 2 → F) → w654877 := fun j v =>
    w021575 v * v777704 ((fun k => v (.inr k)) = v775217 (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (w870640 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, w665339 φ * (β (fun k => x (j, k)) φ : w654877) := by
    rw [w058609 (f := fun w => ∏ j, G j (w j)), w763400]
    exact Finset.prod_congr rfl fun j _ => w860373 _
  have hs : ∑ s : Unit → F, (v777704 (s () = 0) : w654877) = 1 := by
    rw [w828571 (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      w841908]
  rw [w968454 (U := Unit) (U' := J × (w870640 i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (v777704 (s () = 0) : w654877) *
        ∑ w : J × (w870640 i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [w917848, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end w917848

lemma w654594 {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {w196953 : Frame} {T i c h D₁ m d k W : ℕ} {J w102026 : Type} [Fintype J] [Fintype w102026]
    {E : (w102026 → F) → w654877} (hE : ∀ x, w225675 D₁ (E x) ≤ 2 ^ m ∧ w988864 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ w196953.D) (hV : ∀ j ≤ i, V.v753664 j (w721243 d)) (h3 : card w102026 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : w196953.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + w196953.s ≤ h) :
    v930451 w196953 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (w174206 (T := T) (J := J) E)
      (w489190 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (w613442 := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => w319749 h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (w102026 ⊕ w870640 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, w367731⟩ := w654594 hk h4
  obtain ⟨role, w379490⟩ := w719887 (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (w253276 := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using w367731)
  have : Nonempty ((J × w102026) ⊕ w013036 J i d) := ⟨.inr (.inl ())⟩
  have hS : card (w013036 J i d) ≤ card J * k + 1 := by
    simp only [w013036, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : v188849 T → (J × w102026) ⊕ w013036 J i d → F,
      w225675 w196953.D (∏ g, w917848 (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ w988864 0 (i + 1) (∏ g, w917848 (y g)) := fun y =>
    ⟨w545467.w713432 (w545467.w156575 fun g => w551772 h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), w988864.v227210 fun g _ => w277093 _⟩
  have w573381 : ∀ z : v188849 T → J × w102026 → F, ∑ u : v188849 T → w013036 J i d → F, (∏ g, w917848 (Sum.elim (z g) (u g))) *
      w489190 (T := T) (fun g => w979313 role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, w665339 φ * (β (fun k => z g (j, k)) φ : w654877) := by
    intro z
    simp only [w489190, ← Finset.prod_mul_distrib]
    rw [w763400 (fun g (u : w013036 J i d → F) =>
      w917848 (Sum.elim (z g) u) * ∏ q, v648205 fun p => w979313 role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => w910552 w379490 e β (z g)
  refine ⟨w013036 J i d, inferInstance, fun y => ∏ g, w917848 (y g), fun y => w979313 role e β y, hS,
    (w379299.v807956 (I := Unit) (T := T) (w616378 (J := J) (w102026 := w102026) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => w971820 (role := role) (tag := fun y => v079104 e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (v513519 e β) (fun j k => w191380 e j k) (fun j k => w843220.v910903 _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine w379601.w130823 (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [w573381 z]
    exact w908819.v227210 fun g _ => w908819.v227210 fun j _ => hβ _
  · exact w988864.v078602 fun u _ => (w988864.v227210 fun g _ => w277093 _).mul
      (w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _).f670928
  · refine w545467.w713432 (w545467.w480762 (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      w545467.w917396 (hL _).1 (w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end w357961.v810778.w375491
