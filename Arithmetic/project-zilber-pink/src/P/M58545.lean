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
  have hA : ∀ i, w843220 fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).w876644 Sum.inl
  have hB : ∀ i, w843220 fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).w876644 Sum.inl
  have c1 := w285766.w452360 n hA hB ((Comp.w843220.v910903 (.inr 0)).map fun _ => 0) (Comp.w843220.v910903 (.inr 0))
  have c2 := w285766.w452360 n hA hB (w573381.w876644 Sum.inl) (Comp.w843220.v910903 (.inr 1))
  have w915672 := w722664 (Comp.w843220.v910903 (.inr 0 : ι ⊕ Fin 2)) (Comp.w843220.v910903 (.inr 1)) (ho.w876644 Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := w243959 (q := fun x => o x = v777704 (v x = 1 ∧ a x = b x)) (w782360 (w782360 c1 c2) w915672)
    (fun x => ![v777704 (w733006 (a x) < w733006 (b x)), v777704 (w733006 (a x) < w733006 (b x) ∨ w733006 (a x) = w733006 (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [w381184, w381184, w381184, ← w323031.eq_iff]
      have w254759 : ¬ (0 : F) = 1 := zero_ne_one
      generalize w733006 (a x) = A, w733006 (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact w550935 this (by simp; omega)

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
  · exact hrw _
  · exact w437290 _
  · exact Comp.w843220.const (ι := ι) (𝓛.cn u t)
lemma w867779 (hrw : ∀ k, w843220 (rw · k)) (w870350 : ∀ k, w843220 (ar · k)) (w437290 : ∀ k, w843220 (ad · k)) (c i k) :
    w843220 fun x => 𝓛.w246720 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.w843220.const (ι := ι) (w687516 𝓛.b c t)
    · exact hrw _
  · exact w870350 _
  · exact w870350 _
  · exact w398482 hrw w437290 _ _
lemma w494880 (hrw : ∀ k, w843220 (rw · k)) (w870350 : ∀ k, w843220 (ar · k)) (w437290 : ∀ k, w843220 (ad · k)) (k) :
    w843220 fun x => 𝓛.w862662 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact w398482 hrw w437290 _ _
  · exact w870350 _

lemma w448664 (c) {d : (ι → F) → 𝓛.w779882 → 𝓛.w470272 → F} {z : (ι → F) → 𝓛.w189078 → F} (hrw : ∀ k, w843220 (rw · k))
    (hd : ∀ i k, w843220 (d · i k)) (hz : ∀ k, w843220 (z · k)) (k) :
    w516496 (10 * 𝓛.b + 5) fun x => v777704 (z x k = 𝓛.v414273 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact w550935 (w722664 (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact w550935 (w722664 (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (v777704 (i.isLeft = true) : F) * w) (by omega)
    · exact w532318 (a := fun x t => d x i (.inl (some t))) (b := fun _ => w687516 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.w843220.const (ι := ι) _) (hd i _) (hz _)
  · exact w550935 (w722664 (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma w874542 (hy : ∀ k, w843220 (y · k)) (w112801 : w843220 ok) (hrw : ∀ k, w843220 (rw · k)) (w870350 : ∀ k, w843220 (ar · k))
    (w437290 : ∀ k, w843220 (ad · k)) :
    w516496 (1 + ((𝓛.H + 1) * (card 𝓛.w189078 * (10 * 𝓛.b + 5)) + (card 𝓛.w376745 * 𝓛.b + 𝓛.w816339)))
      fun x => v777704 (𝓛.w863699 (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine w550935 (w782360 (w722664 w112801 w112801 w112801 fun u _ _ => u = 1) (w782360
    (w624417 fun c => w624417 fun k => w448664 c (d := fun x => 𝓛.w246720 c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => w867779 hrw w870350 w437290 c i k) (fun _ => hy _) k)
    (w782360 (w624417 fun q => w624417 fun t => w722664 (hy _) (hrw _) w112801 fun u w _ => u = w)
      (w624417 fun r => w722664 (hy _) (hrw _) w112801 fun u w _ => u = w)))) ?_
  simp
end
end w412838

namespace w308973
variable {𝓛 : w412838} {p : w308973 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.v364617)
include hb ok

lemma w568909 (hψ : 𝓛.w473265) (g : v188849 𝓛.T) (y : 𝓛.w142759 → F) :
    𝓛.w863699 y 1 (p.v970709 g) (p.v923275 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.w556193 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.v233583 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = v777704 (p.w049990 (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.v970709 g (.inr (.inr (.inl (r, false)), none)) = v777704 (p.w049990 (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [w308973.v970709, Sum.elim_inr]
    cases p.w049990 (g, .inr (.inl (r, false))) <;> simp [v777704]
  simp only [w412838.w863699, true_and, w814053 ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.w188904 (w408028 hb ok hψ c g) _)

lemma w601601 {Θ : (v188849 𝓛.T → 𝓛.w376745 × Fin 𝓛.b ⊕ (𝓛.w376745 ⊕ 𝓛.w376745 ⊕ Fin 𝓛.w392597) × 𝓛.w470272 → F) → w654877}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : v188849 𝓛.T × 𝓛.w376745 | w733006 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : v188849 𝓛.T × 𝓛.w376745, w733006 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = v777704 (∀ g p v, x g (.inr (.inr p, v)) = w043798 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : v188849 𝓛.T → 𝓛.w080086 → F) : Θ (fun g => 𝓛.w862662 (p.v970709 g) (ar g) g) = v777704 (ar = p.v923275) := by
  have hk : ∀ (o : v188849 𝓛.T × 𝓛.w376745) t, 𝓛.w862662 (p.v970709 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.v233583 o t :=
    fun o t => w814053 ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using w977340 hb ok γ) (fun o => by simpa only [hk] using w424572 hb ok o)]
  refine w279204 ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end w308973

lemma w412838.w880145 (𝓛 : w412838) (w911673 : 𝓛.b ≤ 𝓛.T) : card 𝓛.v834915 ≤ (𝓛.H + 1) * card 𝓛.w189078 := by
  simp only [w412838.v834915, w412838.w189078, w412838.w779882, w412838.w102596, w412838.w613442, w412838.w376745, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.w816339 * 2 + 𝓛.w342685) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.w392597 + 𝓛.w816339 * 2 + 𝓛.w342685)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.w464435 * card 𝓛.w812906)]
lemma w412838.w038307 (𝓛 : w412838) : 𝓛.w392597 + 𝓛.w816339 ≤ card 𝓛.w189078 := by
  simp only [w412838.w189078, w412838.w779882, w412838.w613442, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.w464435 * card 𝓛.w046264), Nat.zero_le (card 𝓛.w464435 * card 𝓛.w812906)]

lemma w412838.w492595 {𝓛 : w412838} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (w911673 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.v834915) < x ∧ card 𝓛.w080086 ≤ x ∧
      c * card 𝓛.w376745 * (card 𝓛.w470272 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.w189078 * (10 * 𝓛.b + 5)) + (card 𝓛.w376745 * 𝓛.b + 𝓛.w816339)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.w880145 w911673
  have hB := 𝓛.w038307
  have w561748 : card 𝓛.w470272 ≤ 4 * 𝓛.T := by
    simp only [w412838.w470272, w412838.w613442, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have w216720 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.w189078 + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.w189078 + card 𝓛.w376745 + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem w593730 {𝓛 : w412838} {x c : ℕ} (hψ : 𝓛.w473265) (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (w911673 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x)
    (w376869 : x ≤ 2 ^ 𝓛.T) : w379299 (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : v853187 𝓛 x) (y : v188849 𝓛.T → 𝓛.w142759 → F) =>
      v777704 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.w758493 fun g k => y g (.inl k)).w556193 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.w758493 fun g k => y g (.inl k)).v233583 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          v777704 ((P.w758493 fun g k => y g (.inl k)).w049990 (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, w755122⟩ := hn 𝓛.w470272
  obtain ⟨s1, s2, w624511, w886459⟩ := 𝓛.w492595 h5 w911673 h7
  have hl := w379299.v807956 (I := v853187 𝓛 x) (T := 𝓛.T) (w412838.w874542 (ι := 𝓛.w290879)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.w843220.v910903 _) (Comp.w843220.v910903 _) (fun _ => Comp.w843220.v910903 _)
    (fun _ => Comp.w843220.v910903 _) (fun _ => Comp.w843220.v910903 _))
  have hp := (w379299.v376620 (I := v853187 𝓛 x) hΘ).comp
    (fun (z : 𝓛.w290879 → F) k => 𝓛.w862662 (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (w412838.w494880 (fun _ => Comp.w843220.v910903 _) (fun _ => Comp.w843220.v910903 _) (fun _ => Comp.w843220.v910903 _))
  have h4 := (((hl.mul hp).w524655 fun _ g => g).v078602).v688623 h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.w142759))
    (fun (P : v853187 𝓛 x) κ p => v777704 (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.w758493 fun g k => κ (g, k)).v970709 p.1))
    (fun P => P.fn) (by simpa using s1) w376869
  refine w379299.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have w112801 := P.ok _ hg
      simp only [w147641 hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [w308973.w601601 hb w112801 w755122 b, mul_comm], w967944, w781523]
      exact w279204 ⟨fun h => ⟨hg, fun g => (w308973.w568909 hb w112801 hψ g (y g)).1 (h g)⟩,
        fun h g => (w308973.w568909 hb w112801 hψ g (y g)).2 (h.2 g)⟩
    · simp only [w689352 hg, zero_mul]
      rw [w689352 fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact w689352 fun h => zero_ne_one h.1

end
end w357961.v810778
