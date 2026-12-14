module

public import P.M84920

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

lemma w532318 {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, w843220 (a · i))
    (hb : ∀ i, w843220 (b · i)) (w573381 : w843220 v) (ho : w843220 o) :
    w516496 (10 * n + 5) fun x => v777704 (o x = v777704 (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, w843220 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => w843220.v910903 _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : w843220 ci) t => v810778.w285766.w452360 n (fun i => (ha i).w876644 Sum.inl)
    (fun i => (hb i).w876644 Sum.inl) h (w t)
  refine w550935 (w243959 (w782360 (w782360 (cmp (w843220.const 0) false) (cmp (w573381.w876644 Sum.inl) true))
    (w722664 (ho.w876644 Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => v777704 (w733006 (a x) < w733006 (b x) ∨ w733006 (a x) = w733006 (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, w381184,
    ← w323031.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize w733006 (a x) = A, w733006 (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace w412838
variable (𝓛 : w412838)
abbrev w142759 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.w189078 ⊕ 𝓛.w376745 × Fin 𝓛.b ⊕ Fin 𝓛.w816339
abbrev w290879 := ((𝓛.w142759 ⊕ Option 𝓛.v834915) ⊕ 𝓛.w080086) ⊕ Fin 𝓛.T

def w863699 (y : 𝓛.w142759 → F) (ok : F) (rw : 𝓛.v834915 → F) (ar : 𝓛.w080086 → F) (ad : v188849 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.v414273 c rw (𝓛.w246720 c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def w862662 (rw : 𝓛.v834915 → F) (ar : 𝓛.w080086 → F) (ad : v188849 𝓛.T) :
    𝓛.w376745 × Fin 𝓛.b ⊕ (𝓛.w376745 ⊕ 𝓛.w376745 ⊕ Fin 𝓛.w392597) × 𝓛.w470272 → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.w246041 rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.w142759 → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.v834915 → F}
  {ar : (ι → F) → 𝓛.w080086 → F} {ad : (ι → F) → v188849 𝓛.T}

lemma w398482 (hrw : ∀ k, w843220 (rw · k)) (w437290 : ∀ k, w843220 (ad · k)) (u k) :
    w843220 fun x => 𝓛.w246041 (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, w437290 _, w843220.const (𝓛.cn u t)]
lemma w867779 (hrw : ∀ k, w843220 (rw · k)) (w870350 : ∀ k, w843220 (ar · k)) (w437290 : ∀ k, w843220 (ad · k)) (c i k) :
    w843220 fun x => 𝓛.w246720 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, w843220.const _, hrw _]
  exacts [w870350 _, w870350 _, w398482 hrw w437290 _ _]
lemma w494880 (hrw : ∀ k, w843220 (rw · k)) (w870350 : ∀ k, w843220 (ar · k)) (w437290 : ∀ k, w843220 (ad · k)) (k) :
    w843220 fun x => 𝓛.w862662 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, w398482 hrw w437290 _ _, w870350 _]

lemma w448664 (c) {d : (ι → F) → 𝓛.w779882 → 𝓛.w470272 → F} {z : (ι → F) → 𝓛.w189078 → F} (hrw : ∀ k, w843220 (rw · k))
    (hd : ∀ i k, w843220 (d · i k)) (hz : ∀ k, w843220 (z · k)) (k) :
    w516496 (10 * 𝓛.b + 5) fun x => v777704 (z x k = 𝓛.v414273 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact w550935 (w722664 (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact w550935 (w722664 (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = v777704 i.isLeft * b) (by omega)
  · exact w532318 (fun t => hd i (.inl (some t))) (fun t => w843220.const (w687516 𝓛.b c t)) (hd _ _) (hz _)
  · exact w550935 (w722664 (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma w874542 (hy : ∀ k, w843220 (y · k)) (w112801 : w843220 ok) (hrw : ∀ k, w843220 (rw · k)) (w870350 : ∀ k, w843220 (ar · k))
    (w437290 : ∀ k, w843220 (ad · k)) :
    w516496 (1 + ((𝓛.H + 1) * (card 𝓛.w189078 * (10 * 𝓛.b + 5)) + (card 𝓛.w376745 * 𝓛.b + 𝓛.w816339)))
      fun x => v777704 (𝓛.w863699 (y x) (ok x) (rw x) (ar x) (ad x)) :=
  w550935 (w782360 (w722664 w112801 w112801 w112801 fun a _ _ => a = 1) (w782360
    (w624417 fun c => w624417 fun k =>
      w448664 c hrw (w867779 hrw w870350 w437290 c) (fun k => hy (.inr (.inl (c, k)))) k) (w782360
    (w624417 fun q => w624417 fun t => w722664 (hy _) (hrw _) w112801 fun a b _ => a = b)
    (w624417 fun r => w722664 (hy _) (hrw _) w112801 fun a b _ => a = b)))) (by simp)
end
end w412838

namespace w308973
variable {𝓛 : w412838} {p : w308973 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.v364617)
include hb ok

lemma w568909 (hψ : 𝓛.w473265) (g : v188849 𝓛.T) (y : 𝓛.w142759 → F) :
    𝓛.w863699 y 1 (p.v970709 g) (p.v923275 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.w556193 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.v233583 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = v777704 (p.w049990 (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.v970709 g (.inr (u, none)) = v777704 (p.w049990 (g, u) ≠ none) := fun u => by
    simp only [v970709, Sum.elim_inr]
    rcases p.w049990 (g, u) with _ | c <;> simp
  simp only [w412838.w863699, true_and, w814053 ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.w188904 (w408028 hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma w601601 {Θ : (v188849 𝓛.T → 𝓛.w376745 × Fin 𝓛.b ⊕ (𝓛.w376745 ⊕ 𝓛.w376745 ⊕ Fin 𝓛.w392597) × 𝓛.w470272 → F) → w654877}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : v188849 𝓛.T × 𝓛.w376745 | w733006 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : v188849 𝓛.T × 𝓛.w376745, w733006 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = v777704 (∀ g p v, x g (.inr (.inr p, v)) = w043798 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : v188849 𝓛.T → 𝓛.w080086 → F) : Θ (fun g => 𝓛.w862662 (p.v970709 g) (ar g) g) = v777704 (ar = p.v923275) := by
  have key : ∀ (o : v188849 𝓛.T × 𝓛.w376745) t, 𝓛.w862662 (p.v970709 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.v233583 o t :=
    fun o t => w814053 ok ..
  rw [hΘ _ (by simpa only [key] using w977340 hb ok) (by simpa only [key] using w424572 hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end w308973

lemma w412838.w880145 (𝓛 : w412838) (w911673 : 𝓛.b ≤ 𝓛.T) : card 𝓛.v834915 ≤ (𝓛.H + 1) * card 𝓛.w189078 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.w464435 = w, card 𝓛.w046264 = l, card 𝓛.w812906 = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.w816339 * 2 + 𝓛.w342685)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.w392597 + (𝓛.w816339 * 2 + 𝓛.w342685))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.w392597 + (𝓛.w816339 * 2 + 𝓛.w342685)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma w412838.w038307 (𝓛 : w412838) : 𝓛.w392597 + 𝓛.w816339 ≤ card 𝓛.w189078 := by
  have : card 𝓛.w779882 * 1 ≤ card 𝓛.w779882 * card (Bool ⊕ 𝓛.w613442) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.w392597 + 𝓛.w816339 ≤ card 𝓛.w779882 := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.w779882]; omega

lemma w412838.w492595 {𝓛 : w412838} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (w911673 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.v834915) < x ∧ card 𝓛.w080086 ≤ x ∧
      c * card 𝓛.w376745 * (card 𝓛.w470272 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.w189078 * (10 * 𝓛.b + 5)) + (card 𝓛.w376745 * 𝓛.b + 𝓛.w816339)) ≤ x := by
  have raw := 𝓛.w880145 w911673
  have w427330 : 𝓛.w392597 + 𝓛.w816339 ≤ (𝓛.H + 1) * card 𝓛.w189078 := 𝓛.w038307.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.w470272 ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.w080086 = (card 𝓛.w376745 + 𝓛.w392597) * card 𝓛.w470272 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have w182631 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have w682313 : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.w189078 + c * card 𝓛.w376745 + card 𝓛.w376745 + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans w682313)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.w189078 + card 𝓛.w376745 + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.w189078 = n, card 𝓛.w376745 = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem w593730 {𝓛 : w412838} {x c : ℕ} (hψ : 𝓛.w473265) (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (w911673 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x)
    (w376869 : x ≤ 2 ^ 𝓛.T) : w379299 (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : v853187 𝓛 x) (y : v188849 𝓛.T → 𝓛.w142759 → F) =>
      v777704 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.w758493 fun g k => y g (.inl k)).w556193 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.w758493 fun g k => y g (.inl k)).v233583 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          v777704 ((P.w758493 fun g k => y g (.inl k)).w049990 (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, w624511, w886459⟩ := w412838.w492595 h5 w911673 h7
  obtain ⟨Θ, hΘ, w872913⟩ := hn 𝓛.w470272
  have hrw : ∀ k, w843220 fun z : 𝓛.w290879 → F => z (.inl (.inl (.inr (some k)))) := fun _ => w843220.v910903 _
  have w870350 : ∀ k, w843220 fun z : 𝓛.w290879 → F => z (.inl (.inr k)) := fun _ => w843220.v910903 _
  have w437290 : ∀ k, w843220 fun z : 𝓛.w290879 → F => z (.inr k) := fun _ => w843220.v910903 _
  have loc := w379299.v807956 (T := 𝓛.T) (I := v853187 𝓛 x) (w550935 (w412838.w874542 (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => w843220.v910903 _) (w843220.v910903 (.inl (.inl (.inr none)))) hrw w870350 w437290) w886459)
  have psi := (w379299.v376620 (I := v853187 𝓛 x) (v708981.mono hΘ w624511)).comp _ (w412838.w494880 hrw w870350 w437290)
  refine (w379299.v688623 h5 ((psi.mul loc).w524655 fun _ g => g).v078602 Sum.inl _ (fun P => P.fn) s1 w376869).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, w781523, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, w841908, one_mul, w308973.w601601 hb (P.ok _ hg) w872913, w967944, w308973.w568909 hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, w864118, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [w689352 fun h => zero_ne_one (h 0).1, mul_zero]

end
end w357961.v810778
