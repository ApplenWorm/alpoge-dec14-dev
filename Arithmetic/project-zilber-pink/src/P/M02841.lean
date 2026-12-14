module

public import P.M50631
import P.M83253
import P.M48715

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical w152346
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def w528058 {U : Type} [Fintype U] (σ : ℕ) (st : U → w599270) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem w058424 {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : w049791) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → w599270 → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (w937357 : ∀ y, w160857 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = v777704 (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      w160857 (-p.b) (g y u (some false)) ∧ w160857 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.w077896 h (card U) σ) :
    w217070 (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, v777704 (I y u))
      (∑ y, ℓ y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → w599270, v777704 (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → w599270,
    v777704 (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (v777704 (I y u) : ℚ) =
      ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (v777704 (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (w798971 (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (w887071 (g y) (fun u => by
        rw [(hg y u).1, w077934]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have w512847 : w160857 0 (∑ y, ℓ y * Z y) := by
    refine w156430 fun y _ => w747128 (w536505 (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (w937357 y) (w156430 fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [w147641 hs, one_mul]
        exact w167103 (g y) (fun u => by rw [(hg y u).1]; exact w164641 _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [w689352 hs, zero_mul]; exact w760507
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := w512847
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma w218547 {U : Type} [Fintype U] {m u σ : ℕ} (g : U → w599270 → w654877)
    (hg : ∀ v t, w225675 D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    w225675 D (∑ st : U → w599270, v777704 (w528058 σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → w599270, ∏ v, w225675 D (g v (st v)) := (w645316 _ _).trans (sum_le_sum
        fun st _ => w162205.trans ((mul_le_of_le_one_left (w603083 _ _)
          (w345654 _)).trans (w493967 _ _)))
    _ = ∏ v, ∑ t, w225675 D (g v t) := w763400 fun v t => w225675 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        w603083 _ _) fun v _ => by
        rw [w010025, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem w736997 {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : w049791} (L : Y → w654877)
    (I : Y → U → Prop)
    (g : Y → U → w599270 → w654877) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, w988864 0 i (L y))
    (hn : ∑ y, w225675 D (L y) ≤ 2 ^ c) (hg : ∀ y u, w279396 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.w077896 h u σ) :
    w217070 (2 / 2 ^ s) (w403448 H i (∑ y, L y * ∏ u, v777704 (I y u)))
      (w403448 H (i + 1) (∑ y, L y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u))) := by
  have w216936 : ∀ y, w988864 i (i + 1) (∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)) := fun y =>
    w988864.v078602 fun st _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun u _ => (hg y u).f670928 _)
  have hP : ∀ e k, w492065 H i (e + Finsupp.single i k) ↔ w492065 H i e := w641916 le_rfl
  have w481299 : ∀ {ι : Type} (s : Finset ι) (f : ι → w654877), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => w009241 s f
  have ex : ∀ b : Y → w654877, (∀ y, w988864 i (i + 1) (b y)) →
      w403448 H i (∑ y, L y * b y) = ∑ y, w403448 H i (L y) * ev (b y) := fun b hb => by
    simp only [w403448, w009241]; exact sum_congr rfl fun y _ => w395125 hP (hb y)
  have hl : ∑ y, |w403448 H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => w891565 hi (hL y)).trans hn
  have w354342 := w058424 (s := s) p (fun y => w403448 H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => w747128 (w154747 hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : w225675 D (∑ y, L y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, w225675 D (L y) * 2 ^ (u * (p.m + 2)) := (w645316 _ _).trans (sum_le_sum
          fun y _ => w162205.trans (mul_le_mul_of_nonneg_left
            (w218547 _ (fun v t => (hg y v).norm t) hU) (w603083 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (w988864.v078602 fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((w216936 y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => w988864.v227210 fun u _ => (w849728.v777704 _).f670928]
  rw [ex _ w216936] at ht
  simp only [w481299, w254328, w154589, w336985] at ht ⊢
  exact (w354342.trans ht).mono (le_of_eq (by ring))

lemma w279396.v125779 (p : w049791) : w279396 D i p True fun s => v777704 (s = none) :=
  ⟨fun _ => (w849728.v777704 _).f670928, by simp only [w010025, w154589]; simp,
    by rw [w154589]; simp, by rw [w154589]; simp [w760507], by rw [w154589]; simp [w760507],
    fun _ => (w345654 _).trans (one_le_pow₀ one_le_two)⟩

lemma w279396.mono {p p' : w049791} {I : Prop} {g : w599270 → w654877} (h : w279396 D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : w279396 D i p' I g :=
  ⟨h.f670928, h.sum, h.small.trans (by gcongr; norm_num), w747128 h.pole (by omega),
    w747128 h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem w493864 {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : w213904 → Prop)
    (T : X → Y → w654877)
    (hT : w459961 n T) (he : ∀ x y, w988864 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, v725453 e ≤ d) :
    ((Matrix.of fun x y => w310899 P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast w703483 (i := i) P T A B hAB fun x y e w681963 =>
          ⟨fun j hj => (he x y e w681963 j hj).2, hd x y e w681963⟩
    _ ≤ _ := by push_cast; gcongr

theorem w522606 {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, w217070 (1 / (16 * card X)) (v777704 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  w056803 A hA hc

namespace w459961
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → w654877}
lemma mono (h : w459961 n T) (e : n ≤ n') : w459961 n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : w459961 n T) (e : ∀ x y, T' x y = T x y) : w459961 n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : w459961 n T) (f : X' → X) (g : Y' → Y) : w459961 n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : w459961 n T) : w459961 n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → w654877) : w459961 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → w654877) : w459961 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → w654877) : w459961 (card X) T :=
  ⟨X, inferInstance, fun m x => v777704 (m = x), fun m y => T m y, le_rfl,
    fun x y => (w967944 x fun m => T m y).symm⟩
lemma mul (h : w459961 n T) (h' : w459961 n' T') : w459961 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', w860464, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 w860464 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma w982453 [Fintype J] {T : J → X → Y → w654877} (h : ∀ j, w459961 n (T j)) :
    w459961 (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma v078602 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → w654877} (h : w459961 n T) :
    w459961 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end w459961

open W (F)
def v468098 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → w654877) : Prop :=
  w459961 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace v468098
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → w654877}
lemma mono (h : v468098 sd b T) (e : b ≤ b') : v468098 sd b' T :=
  w459961.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : v468098 sd b T) (e : ∀ x, T' x = T x) : v468098 sd b T' :=
  w459961.congr h fun _ _ => e _
lemma v665726 : v468098 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma v121055 {w020741 : Λ' → Bool} (h : v468098 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, w020741 j = sd i → x j = y j) → g x i = g y i) :
    v468098 w020741 b fun x => T (g x) :=
  (w459961.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma w876644 {w020741 : Λ' → Bool} (h : v468098 sd b T) (r : Λ → Λ') (e : ∀ i, w020741 (r i) = sd i) :
    v468098 w020741 b fun x => T fun i => x (r i) :=
  h.v121055 (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma v807956 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : v468098 sd 0 T := by
  unfold v468098; rw [Real.rpow_zero]
  cases p
  · exact (w459961.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (w459961.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : v468098 sd b T) (h' : v468098 sd b' T') : v468098 sd (b + b') fun x => T x * T' x := by
  unfold v468098; rw [Real.rpow_add two_pos]; exact w459961.mul h h'
lemma v227210 [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → w654877} (h : ∀ j, v468098 sd (b j) (T j)) :
    v468098 sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using v807956 (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma v078602 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → w654877} (p : Λ' → Bool) (h : v468098 (Sum.elim sd p) b T) :
    v468098 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (w459961.v078602 (w459961.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma w386586 (i j : Λ) : v468098 sd (if sd i = sd j then 0 else 1) fun x => v777704 (x i = x j) := by
  split_ifs with hs
  · exact v807956 (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : w459961 (2 ^ (1 : ℝ)) fun a b : F => (v777704 (a = b) : w654877) := (w459961.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact w279204 eq_comm
lemma w982453 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → w654877}
    (h : ∀ j, v468098 sd b (T j)) : v468098 sd (b + n) fun x => ∑ j, T j x := by
  unfold v468098 at h ⊢
  refine (w459961.w982453 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end v468098

end
end w357961.v810778
