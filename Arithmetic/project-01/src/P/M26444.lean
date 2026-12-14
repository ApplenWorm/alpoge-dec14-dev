module

public import P.M37345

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

lemma w510797 (s : SignType) : w524161 (v775217 s 0) (v775217 s 1) = s := by cases s <;> simp [w524161, v775217]

section w686546
variable {J w253276 Q N : Type}

structure w590432 (role : Q × N → J ⊕ w253276) : Prop where
  w247121 : ∀ j, ∃ p, role p = .inl j
  w939384 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma w719887 [Fintype J] [Fintype w253276] [Fintype Q] [Fintype N] [Nonempty w253276] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card w253276 + n ≤ card N) : ∃ role : Q × N → J ⊕ w253276, w590432 role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (w253276 ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty w253276›
  let w238639 : Q × Fin n → J ⊕ w253276 := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ w253276 := Function.extend f (Sum.elim .inr fun a => w238639 (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, w238639, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {w613442 Kv : Type} {role : Q × N → J ⊕ (w613442 → F)}

def v672741 (role : Q × N → J ⊕ (w613442 → F)) (tb : (w613442 → F) → Kv → F) (tag : J → w613442 → F) (val : J → Kv → F)
    (p : Q × N × (w613442 ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma w633018 [Fintype J] [Fintype Q] (h : w590432 role) (tb : (w613442 → F) → Kv → F) (tag : J → w613442 → F)
    (val : J → Kv → F) : ∏ q, v648205 (fun p => v672741 role tb tag val (q, p)) = ∏ j, v777704 (val j = tb (tag j)) := by
  simp only [v648205, w781523]
  refine w279204 ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.w247121 j
    obtain ⟨b, hb⟩ := h.w939384 q (tag j)
    funext k
    simpa [v672741, ha, hb] using H q a b (fun k => by simp [v672741, ha, hb]) k
  · have key : ∀ a, v672741 role tb tag val (q, a, .inr k) = tb (fun k => v672741 role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [v672741]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma w971820 {ι : Type} [Nonempty ι] (tb : (w613442 → F) → Kv → F) {tag : (ι → F) → J → w613442 → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, w843220 (tag · j k)) (h2 : ∀ j k, w843220 (val · j k)) (p : Q × N × (w613442 ⊕ Kv)) :
    w843220 fun x => v672741 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [v672741]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact w843220.const _
end w686546

section w917848
variable {J w102026 w613442 : Type} [Fintype J] {i d : ℕ}

abbrev w013036 (J : Type) (i d : ℕ) := Unit ⊕ J × (w870640 i d ⊕ Fin 2)

def w021575 (u : w870640 i d ⊕ Fin 2 → F) : w654877 := w665339 (fun a => u (.inl a)) * (w524161 (u (.inr 0)) (u (.inr 1)) : w654877)

def w917848 (y : (J × w102026) ⊕ w013036 J i d → F) : w654877 :=
  v777704 (y (.inr (.inl ())) = 0) * ∏ j, w021575 fun a => y (.inr (.inr (j, a)))

lemma w616378 [V : Val] (hV : ∀ j ≤ i, V.v753664 j (w721243 d)) :
    w516496 (1 + card J * ((i + 1) * 1 + 1)) (w917848 (J := J) (w102026 := w102026) (i := i) (d := d)) := by
  have w573381 : ∀ a : (J × w102026) ⊕ w013036 J i d, w843220 fun y : (J × w102026) ⊕ w013036 J i d → F => y a := w843220.v910903
  refine (w516496.v122109 (w573381 (.inr (.inl ()))) (w573381 (.inr (.inl ()))) (w573381 (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (w613196 fun j => w516496.mul ?_ ?_)
  · exact w550935 (w613196 fun l : Fin (i + 1) => w516496.w939384 (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => w573381 (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact w516496.val (w573381 (.inr (.inr (j, .inr 0)))) (w573381 (.inr (.inr (j, .inr 1)))) (w573381 (.inr (.inl ())))
      fun a b _ => (w524161 a b : w654877)

lemma w782175 {D : ℕ} (hD : 2 ^ d ≤ D) (u : w870640 i d ⊕ Fin 2 → F) : w225675 D (w021575 u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := w162205
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (w910940 hD _) (w849728.coe _).w847700 (w603083 _ _) (by positivity)
    _ = _ := mul_one _

lemma w551772 {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × w102026) ⊕ w013036 J i d → F) :
    w225675 D (w917848 y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := w162205
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (w345654 _) ((w493967 _ _).trans
        (prod_le_prod₀ (fun _ _ => w603083 _ _) fun _ _ => w782175 hD _)) (w603083 _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma w277093 (y : (J × w102026) ⊕ w013036 J i d → F) : w988864 0 (i + 1) (w917848 y) :=
  (w849728.v777704 _).f670928.mul (w988864.v227210 fun _ _ => (w474602 _).mul (w849728.coe _).f670928)

def v079104 (e : w102026 ⊕ w870640 i d ↪ w613442) (y : (J × w102026) ⊕ w013036 J i d → F) (j : J) : w613442 → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def v513519 (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType) (t : w613442 → F) : Fin 2 → F :=
  v775217 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma w191380 (e : w102026 ⊕ w870640 i d ↪ w613442) (j : J) (k : w613442) : w843220 (v079104 e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [v079104, e.injective.extend_apply]
    cases a <;> exact w843220.v910903 _
  · simp only [v079104, Function.extend_apply' _ _ _ h]
    exact w843220.const _

omit [Fintype J] in
lemma w197342 (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType)
    (y : (J × w102026) ⊕ w013036 J i d → F) (j : J) :
    v513519 e β (v079104 e y j) = v775217 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [v513519, v079104, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma w860373 (β : (w870640 i d → F) → SignType) :
    ∑ u : w870640 i d ⊕ Fin 2 → F, w021575 u * v777704 ((fun k => u (.inr k)) = v775217 (β fun a => u (.inl a))) =
      ∑ φ, w665339 φ * (β φ : w654877) := by
  rw [w968454]
  refine sum_congr rfl fun φ _ => ?_
  simp only [w021575, Sum.elim_inl, Sum.elim_inr, mul_comm _ (v777704 _)]
  rw [w967944 (v775217 (β φ)) fun v => w665339 φ * (w524161 (v 0) (v 1) : w654877), w510797]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (w613442 → F)}

def w979313 (role : Q × N → J ⊕ (w613442 → F)) (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType)
    (y : (J × w102026) ⊕ w013036 J i d → F) : Q × N × (w613442 ⊕ Fin 2) → F :=
  v672741 role (v513519 e β) (v079104 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma w910552 (h : w590432 role) (e : w102026 ⊕ w870640 i d ↪ w613442) (β : (w102026 → F) → (w870640 i d → F) → SignType) (x : J × w102026 → F) :
    ∑ u : w013036 J i d → F, w917848 (Sum.elim x u) * ∏ q, v648205 (fun p => w979313 role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, w665339 φ * (β (fun k => x (j, k)) φ : w654877) := by
  simp only [w979313, w633018 h, w197342, w917848, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← w860373]
  rw [w968454, ← w763400, ← w058609]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [w828571 (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, w841908, one_mul]
end w917848

lemma w389274 {T D n : ℕ} {f : v188849 T → w654877} (h : ∀ g, w225675 D (f g) ≤ 2 ^ n) : w225675 D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := w493967 _ _
    _ ≤ ∏ _g : v188849 T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => w603083 _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma w654594 {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {w196953 : Frame} {T i c h D₁ m d k W : ℕ} {J w102026 : Type} [Fintype J] [Fintype w102026]
    {E : (w102026 → F) → w654877} (hE : ∀ x, w225675 D₁ (E x) ≤ 2 ^ m ∧ w988864 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ w196953.D) (hV : ∀ j ≤ i, V.v753664 j (w721243 d)) (h3 : card w102026 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : w196953.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + w196953.s ≤ h) :
    v930451 w196953 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (w174206 (T := T) (J := J) E)
      (w489190 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (w613442 := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => w319749 h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (w102026 ⊕ w870640 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := w654594 (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := w719887 (J := J) (w253276 := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card w102026)]
  have hA : card (w013036 J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : v188849 T → (J × w102026) ⊕ w013036 J i d → F, w225675 w196953.D (∏ g, w917848 (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => w389274 fun g => (w551772 h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : v188849 T → (J × w102026) ⊕ w013036 J i d → F, w988864 0 (i + 1) (∏ g, w917848 (x g)) :=
    fun x => w988864.v227210 fun g _ => w277093 _
  have hs : ∀ x : v188849 T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, w849728 (w489190 x) :=
    fun x => w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _
  refine ⟨w013036 J i d, inferInstance, fun x => ∏ g, w917848 (x g), w979313 role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    w971820 _ (w191380 e) fun j t => w843220.v910903 _, fun h' => ?_⟩
  · refine (w379299.v807956 (w616378 hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine w379601.w130823 (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => w988864.v078602 fun u _ => (he _).mul (hs _).f670928) (fun z _ _ => ?_) hc
  · simp only [w489190, ← prod_mul_distrib]
    rw [w763400 fun g u => w917848 (Sum.elim (z g) u) * ∏ q, v648205 fun p => w979313 role e β (Sum.elim (z g) u) (q, p)]
    simp only [w910552 hr]
    exact w908819.v227210 fun g _ => w908819.v227210 fun j _ => hβ _
  · have hu : (card (v188849 T → w013036 J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (v188849 T → w013036 J i d → F) = 2 ^ (card (w013036 J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := w645316 _ _
      _ ≤ ∑ _u : v188849 T → w013036 J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          w162205.trans (mul_le_mul (hn _) (hs _).w847700 (w603083 _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end w357961.v810778.w375491
