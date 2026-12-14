module

public import P.M64527
public import P.M19270

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace v412880
variable {P : Type} (F : v412880 P)

def w499150 (O : Option w724855) (F : v412880 P) : Prop := ∀ O' ∈ O, F.v974137 O'

private theorem w499150.v663963 {Q : Type} {O : Option w724855} {F : v412880 P} (hF : F.w499150 O)
    (f : Q → P) : (F.v663963 f).w499150 O :=
  fun O' h => v974137.v663963 (hF O' h) f

private theorem w985142 {Z Ω : Type} [Fintype Ω] {O : Option w724855} (hF : F.w499150 O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, w927910, hle⟩ : ∃ G : v412880 (P ⊕ Z), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.w075261 w hw hw1 σ).imp fun _ h => ⟨by simp [w499150], h⟩
    | some O => exact (F.w402295 O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, w927910, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.w153851 _ a b))

private noncomputable def w501368 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem v467792 {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b => ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def v929462 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def v200100 : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem w166927 (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (v929462 a) (Sum.elim id (w501368 N ω) a) ≤ F.v200100 a := by
  rcases a with p | z <;> simp [v929462, v200100, w501368, F.w471543]
  split_ifs <;> simp [F.w471543, F.w147118]

private theorem w589369 {O : Option w724855} (hF : F.w499150 O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : v412880 (P ⊕ P × P × ℝ), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.v200100 a + F.d (v929462 a) (v929462 b) + F.v200100 b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, w927910, w779249⟩ :=
    F.w985142 hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (w501368 N)
  refine ⟨G, hG, w927910, fun a b => (w779249 a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.w166927 N ω a
    rw [F.v866139] at h1
    linarith [F.w166927 N ω b,
      F.w707229 (Sum.elim id (w501368 N ω) a) (v929462 a) (Sum.elim id (w501368 N ω) b),
      F.w707229 (v929462 a) (v929462 b) (Sum.elim id (w501368 N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := v467792 hN hr
  have hd := F.w147118 p q
  refine ⟨(w779249 _ _).trans ?_, (w779249 _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, w501368, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.w471543, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem w790488 (O : Option w724855) (hF : F.w499150 O) :
    ∃ G : v412880 (P ⊕ P × P × ℝ), G.w499150 O ∧ G.v663963 Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG w927910 w075897 w721362 using
    fun n : ℕ => F.w589369 hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, w169742⟩ :=
    w326539 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => w075897 n a b⟩
  have w908336 : L.v663963 Sum.inl = F := v412880.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← w927910 n]; rfl)
  refine ⟨L, fun O' h => w169742 O' (.of_forall fun n => hG n O' h), w908336, fun p q r hr => ?_⟩
  have w660186 : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.w153851 Sum.inl p q, w908336]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (w229311 hL _ _) t fun n => by
    simpa using (w721362 n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (w229311 hL _ _) tendsto_const_nhds
    fun n => (w721362 n p q r hr).2
  have h3 := L.w707229 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [w660186] at h3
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

private theorem v425721.w574275 {n : ℕ} {t : v425721 P} (h : t.depth ≤ n) :
    t.v189190 n = .inl t := by
  cases t with
  | of p => rfl
  | w281695 a b r => simp only [v425721.v189190]; exact if_pos h

private def v942538 (n : ℕ) (H K : v412880 (v425721 P)) : Prop :=
  ∀ x : w048932 (v425721 P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem v942538.v472062 {n : ℕ} {H K : v412880 (v425721 P)} (h : v942538 n H K) {a b : v425721 P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem w277124 {O : Option w724855} (n : ℕ)
    (H : {H : v412880 (v425721 P) // H.w499150 O}) :
    ∃ K : {H : v412880 (v425721 P) // H.w499150 O}, v942538 n K.1 H.1 ∧
      ∀ a b : v425721 P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.w281695 a b r) = r * H.1.d a b ∧ K.1.d (.w281695 a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, w157548⟩ := H.1.w790488 O H.2
  refine ⟨⟨G.v663963 (v425721.v189190 n), hG.v663963 _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : v425721.v189190 n ∘ x.y = Sum.inl ∘ x.y := funext fun v => v425721.w574275 (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : v425721.v189190 n (.w281695 a b r) = .inr (a, b, r) := by
    simp only [v425721.v189190]; exact if_neg (by omega)
  simp only [w153851, v425721.w574275 (show a.depth ≤ n by omega),
    v425721.w574275 (show b.depth ≤ n by omega), hg]
  exact w157548 a b r hr

theorem w362773 (O : Option w724855) (hF : F.w499150 O) :
    ∃ (Q : Type) (G : w615083 Q) (i : P → Q), G.tov412880.v663963 i = F ∧ G.tov412880.w499150 O := by
  choose R hRA w528665 using
    fun n (H : {H : v412880 (v425721 P) // H.w499150 O}) => w277124 n H
  let S : ℕ → {H : v412880 (v425721 P) // H.w499150 O} := fun n =>
    Nat.rec ⟨F.v663963 v425721.v117186, hF.v663963 _⟩ R n
  have w050415 : ∀ n m, n ≤ m → v942538 n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : w048932 (v425721 P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : w048932 (v425721 P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (w050415 _ m hm x (hD x)).symm
  obtain ⟨L, w980278, w169742⟩ := w012947 (fun m => (S m).1) _ lim
  have agree : ∀ k, v942538 k L (S k).1 := fun k x hx => by
    rw [w980278]
    exact (w050415 _ _ (le_max_left _ k) x (hD x)).symm.trans (w050415 k _ (le_max_right _ k) x hx)
  refine ⟨v425721 P, ⟨L, v425721.w281695, fun p q r hr => ?_⟩, v425721.of, ?_,
    fun O' h => w169742 O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).v472062 (h.trans (Nat.le_succ _)) (le_refl (v425721.w281695 p q r).depth),
      (agree _).v472062 (le_refl (v425721.w281695 p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).v472062 h h']
    exact w528665 _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem v954721 : ∃ (Q : Type) (G : w615083 Q) (i : P → Q), G.tov412880.v663963 i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.w362773 none (by simp [w499150])
  exact ⟨Q, G, i, h⟩

theorem w696864 {O : w724855} (hF : F.v974137 O) :
    ∃ (Q : Type) (G : w615083 Q) (i : P → Q), G.tov412880.v663963 i = F ∧ G.v974137 O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.w362773 (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end v412880

end w357961
