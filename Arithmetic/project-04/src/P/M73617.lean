module

public import P.M64527
public import P.M19270

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace v412880
variable {P : Type} (F : v412880 P)

def w499150 (O : Option w724855) (F : v412880 P) : Prop := ∀ O' ∈ O, F.v974137 O'

private theorem w499150.v663963 {Q : Type} {O : Option w724855} {F : v412880 P} (hF : F.w499150 O) (f : Q → P) :
    (F.v663963 f).w499150 O := fun O' h => v974137.v663963 (hF O' h) f

private theorem w985142 {Z Ω : Type} [Fintype Ω] {O : Option w724855} (hF : F.w499150 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : v412880 (P ⊕ Z), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      ∀ x : w048932 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.w075261 w hw hw1 σ).imp fun _ h => ⟨by simp [w499150], h⟩
    | some O =>
      exact (F.w402295 O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, w536946, hle⟩ := ext
  refine ⟨G, hG, w536946, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (w156992 (w472680 (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.w153851]
  rfl

private noncomputable def w501368 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem v467792 {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def v929462 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def v200100 : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem w166927 (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (v929462 a) (Sum.elim id (w501368 N ω) a) ≤ F.v200100 a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [v929462, v200100, F.w471543]
  · simp only [v929462, v200100, w501368, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.w471543 p).trans_le (F.w147118 p q)]

private theorem w589369 {O : Option w724855} (hF : F.w499150 O) {N : ℕ} (hN : 0 < N) :
    ∃ G : v412880 (P ⊕ P × P × ℝ), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.v200100 a + F.d (v929462 a) (v929462 b) + F.v200100 b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, w536946, hle⟩ := F.w985142 hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (w501368 N)
  refine ⟨G, hG, w536946, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.w166927 N ω a
    have hb := F.w166927 N ω b
    have t₁ := F.w707229 (Sum.elim id (w501368 N ω) a) (v929462 a) (Sum.elim id (w501368 N ω) b)
    have t₂ := F.w707229 (v929462 a) (v929462 b) (Sum.elim id (w501368 N ω) b)
    rw [F.v866139] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := v467792 hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, w501368, apply_ite (F.d p), apply_ite (F.d · q), F.w471543, hs] at h₁ h₂
    have hd := F.w147118 p q
    constructor <;> nlinarith

theorem w790488 (O : Option w724855) (hF : F.w499150 O) :
    ∃ G : v412880 (P ⊕ P × P × ℝ), G.w499150 O ∧ G.v663963 Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG w536946 w700477 w157548 using fun n : ℕ => F.w589369 hF n.succ_pos
  obtain ⟨H, hH, w245098⟩ := w326539 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => w700477 n a b⟩
  have w774521 : H.v663963 Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← w536946 n]
    rfl
  refine ⟨H, fun O' h => w245098 O' (.of_forall fun n => hG n O' h), w774521, fun p q r hr => ?_⟩
  have w032394 : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (w229311 hH _ _) w032394 fun n => (w157548 n p q r hr).1
  have h₂ := le_of_tendsto' (w229311 hH _ _) fun n => (w157548 n p q r hr).2
  have w881442 := H.w707229 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.w153851, w774521] at w881442
  constructor <;> linarith

private inductive v425721 (P : Type) : Type
  | of (p : P)
  | w281695 (a b : v425721 P) (r : ℝ)

private def v425721.depth : v425721 P → ℕ
  | .of _ => 0
  | .w281695 a b _ => max a.depth b.depth + 1

private def v425721.v117186 : v425721 P → P
  | .of p => p
  | .w281695 a _ _ => a.v117186

private def v425721.v189190 (n : ℕ) : v425721 P → v425721 P ⊕ v425721 P × v425721 P × ℝ
  | .of p => .inl (.of p)
  | .w281695 a b r => if max a.depth b.depth + 1 ≤ n then .inl (.w281695 a b r) else .inr (a, b, r)

private theorem v425721.w574275 {n : ℕ} {t : v425721 P} (h : t.depth ≤ n) : t.v189190 n = .inl t := by
  cases t with
  | of p => rfl
  | w281695 a b r => exact ite_eq_left h

private def v942538 (n : ℕ) (H K : v412880 (v425721 P)) : Prop :=
  ∀ x : w048932 (v425721 P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem v942538.v472062 {n : ℕ} {H K : v412880 (v425721 P)} (h : v942538 n H K) {a b : v425721 P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (w156992 _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem w277124 {O : Option w724855} (n : ℕ) (H : {H : v412880 (v425721 P) // H.w499150 O}) :
    ∃ K : {H : v412880 (v425721 P) // H.w499150 O}, v942538 n K.1 H.1 ∧
      ∀ a b : v425721 P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.w281695 a b r) = r * H.1.d a b ∧ K.1.d (.w281695 a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, w536946, w157548⟩ := H.1.w790488 O H.2
  refine ⟨⟨G.v663963 (v425721.v189190 n), hG.v663963 _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : v425721.v189190 n ∘ x.y = Sum.inl ∘ x.y := funext fun v => v425721.w574275 (hx v)
    rw [← w536946]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (v425721.w281695 a b r).v189190 n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [w153851, hnew, v425721.w574275 (show a.depth ≤ n by omega),
      v425721.w574275 (show b.depth ≤ n by omega)]
    exact w157548 a b r hr

theorem w362773 (O : Option w724855) (hF : F.w499150 O) :
    ∃ (Q : Type) (G : w615083 Q) (i : P → Q), G.tov412880.v663963 i = F ∧ G.tov412880.w499150 O := by
  choose next w763468 w157548 using w277124 (P := P) (O := O)
  let S : ℕ → {H : v412880 (v425721 P) // H.w499150 O} := Nat.rec ⟨F.v663963 v425721.v117186, hF.v663963 _⟩ next
  have w050415 : ∀ n m, n ≤ m → v942538 n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (w763468 m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, w107972, w245098⟩ := w012947 (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (w050415 _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, v942538 n G (S n).1 := fun n x hx => by
    rw [w107972]
    exact (w050415 _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨v425721 P, ⟨G, v425721.w281695, fun a b r hr => ?_⟩, v425721.of, ?_,
    fun O' h => w245098 O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).v472062 ha hb, (hG _).v472062 (b := .w281695 a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).v472062 (a := .w281695 a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact w157548 _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := v425721.of ∘ x.y } fun _ => le_rfl

theorem v954721 : ∃ (Q : Type) (G : w615083 Q) (i : P → Q), G.tov412880.v663963 i = F :=
  let ⟨Q, G, i, h, _⟩ := F.w362773 none (by simp [w499150]); ⟨Q, G, i, h⟩

theorem w696864 {O : w724855} (hF : F.v974137 O) :
    ∃ (Q : Type) (G : w615083 Q) (i : P → Q), G.tov412880.v663963 i = F ∧ G.v974137 O :=
  let ⟨Q, G, i, h, h'⟩ := F.w362773 (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end v412880

end w357961
