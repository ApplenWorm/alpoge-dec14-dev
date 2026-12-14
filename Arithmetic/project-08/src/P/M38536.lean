module

public import P.M43738

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w249114
variable {𝓛 : w412838} {x c s α sc w204662 : ℕ}

def v498322 (γ : 𝓛.w141995) (g : v188849 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : v853187 𝓛 x) (w720778 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → F) → w654877)
    (w : v188849 𝓛.T → w486039 𝓛 → F) (γ : 𝓛.w141995) (u : v188849 𝓛.T → w809819 𝓛 → F) : w654877 :=
  v777704 (P.good (v498322 γ)) * ((P.w758493 (v498322 γ)).w887237 γ (w148901 w) * (P.w758493 (v498322 γ)).w615379 0 γ (w918597 0 w) (w228768 u 0)) *
    (P.w758493 (v498322 γ)).w615379 1 γ (w918597 1 w) (w228768 u (.last _)) *
    ∏ c, w720778 c fun g i => w006535 (P.w758493 (v498322 γ)) w γ u g (w974793 c i)

def w626251 (𝓛 : w412838) : (v188849 𝓛.T → w809819 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.w421579) where
  toFun := w228768
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma w326862 (P : v853187 𝓛 x) (w720778 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → F) → w654877)
    (w : v188849 𝓛.T → w486039 𝓛 → F) :
    ∑ b : v188849 𝓛.T → w452882 𝓛 ⊕ w809819 𝓛 → F, term P w720778 w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.v489398 (w148901 w) (fun c z a b => w720778 c (v769418 z a b)) (w918597 0 w) (w918597 1 w) := by
  rw [@w237577 Val.v509967]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (w626251 𝓛) _ _ fun u => ?_
  simp only [term, w815681]
  rfl

def w688586 (𝓛 : w412838) (x sc w204662 : ℕ) : Prop :=
  @w379299 Val.v509967 _ _ _ sc w204662 fun (P : v853187 𝓛 x) (y : v188849 𝓛.T → Fin 𝓛.k₀ ⊕ w076845 𝓛 → F) =>
    v777704 (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = v923614 (P.w758493 fun g k => y g (.inl k)))

lemma w457250 {p : w308973 𝓛} {y : v188849 𝓛.T → w076845 𝓛 → F} : y = v923614 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.w556193 c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.v233583 (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = v777704 (p.w049990 (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma w247702 (V : Val) : Val.v509967.Le V := fun t => Empty.elim t

variable [V : Val] {w720778 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → F) → w654877}

lemma w924721 (hc : w688586 𝓛 x sc w204662) (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, w152878 s α (w720778 c)) :
    w379299 (card (w076845 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.w816339 + 𝓛.w342685) + 2 * (c * card 𝓛.w376745 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (w204662 + (𝓛.H + 1) * α)
      fun (P : v853187 𝓛 x) (y : v188849 𝓛.T → w486039 𝓛 ⊕ w452882 𝓛 ⊕ w809819 𝓛 → F) => term P w720778 (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨w872245, w747348, w583709⟩ := w070754 (𝓛 := 𝓛)
  obtain ⟨w114059, l1, w079641⟩ := w866789 hn hb 0 0
  obtain ⟨w052507, r1, r2⟩ := w866789 hn hb 1 (.last _)
  have w556193 := (w379299.lift' (w247702 V) hc).w876644
    (κ := w772616 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := w379299.v227210 fun c => ((hB c).w002935 fun _ : v853187 𝓛 x => ()).w876644 (w974793 c)
  have w917848 := w556193.mul ((w379299.v376620 (v708981.mul (v708981.mul w747348 l1) r1)).mul cells)
  refine (w379299.elim w917848 (fun P y => v923614 (P.w758493 fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = v923614 (P.w758493 fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (v923614 (P.w758493 fun g k => y g (.inr (.inl (.inl k)))) g)) =
        w006535 (P.w758493 (v498322 fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (v498322 fun g k => y g (.inr (.inl k))) := hg
    rw [w147641 ⟨hg, rfl⟩, w147641 rfl, term, w147641 hg', e, w583709, w079641 _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [w689352 hg, zero_mul]
    by_cases h : b = v923614 (P.w758493 fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (v498322 fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, w689352 hg']
      simp only [zero_mul, mul_zero]
    · rw [w689352 h, zero_mul]

lemma w252133 (𝓛 : w412838) : w152878 (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.w376745 + 𝓛.w342685)) 𝓛.T
    fun y : v188849 𝓛.T → 𝓛.v921748 ⊕ w486039 𝓛 → F =>
      v777704 ((fun g k => y g (.inr k)) = fun g (k : w486039 𝓛) => 𝓛.w343252 (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((w379299.lift' (w247702 V) (w812587 𝓛.ε (𝓛.w376745 ⊕ Fin 𝓛.w342685) fun _ => True)).w876644
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => w279204 ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [w412838.w343252] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [w412838.w343252] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma w907221 (hc : w688586 𝓛 x sc w204662) (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, w152878 s α (w720778 c)) :
    w379299 (card (w486039 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.w376745 + 𝓛.w342685) + (card (w452882 𝓛 ⊕ w809819 𝓛) +
             (card (w076845 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.w816339 + 𝓛.w342685) + 2 * (c * card 𝓛.w376745 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (w204662 + (𝓛.H + 1) * α)) fun (P : v853187 𝓛 x) (y : v188849 𝓛.T → 𝓛.v921748 → F) =>
      P.v489398 (fun a => 𝓛.w343252 y (a.1, .inr a.2)) (fun c z a b => w720778 c (v769418 z a b)) (𝓛.w755921 0 y) (𝓛.w755921 1 y) := by
  have w395860 : w379299 _ _ fun (P : v853187 𝓛 x) (w : v188849 𝓛.T → w486039 𝓛 → F) =>
      P.v489398 (w148901 w) (fun c z a b => w720778 c (v769418 z a b)) (w918597 0 w) (w918597 1 w) :=
    (w924721 hc hn hb hB).v078602.mono le_rfl le_rfl fun P w => w326862 P w720778 w
  refine w379299.elim (((w252133 𝓛).w002935 fun _ => ()).mul (w395860.w876644 (κ := 𝓛.v921748 ⊕ w486039 𝓛) .inr))
    (fun _ y g k => 𝓛.w343252 y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.w343252 y (g, k.1) k.2
  · subst h; rfl
  · rw [w689352 h, zero_mul, zero_mul]

omit V in
lemma w803802 {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (w911673 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have w748634 : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have w874698 : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans w874698)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (w911673.trans w874698)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) w748634).trans h7
  have w560602 : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma w397270 (W w342685 w392597 w816339 H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + w342685) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + w342685) + (w392597 + (w816339 + w342685)) * (L * 2) + (H + 1 + 1) * (W * L) + w816339 +
      L * 2 * (w816339 + w342685) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (w392597 + (w816339 + w342685))) := by
  have := Nat.mul_le_mul_left w816339 hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (w342685 * L), Nat.zero_le (w392597 * L), Nat.zero_le (w816339 * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * w342685 * L), Nat.zero_le (l * w392597 * L), Nat.zero_le (l * w816339 * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma v022012 (h5 : 10 ^ 8 ≤ 𝓛.T) (w911673 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (w486039 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.w376745 + 𝓛.w342685) + (card (w452882 𝓛 ⊕ w809819 𝓛) +
        (card (w076845 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.w816339 + 𝓛.w342685) +
        2 * (c * card 𝓛.w376745 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.w376745 + (𝓛.l + 2) * card 𝓛.w836223) := by
  have h1 := w803802 (A := (𝓛.H + 1) * card 𝓛.w189078) h5 w911673 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := w397270 (card 𝓛.w376745) 𝓛.w342685 𝓛.w392597 𝓛.w816339 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (w486039 𝓛) = (card 𝓛.w376745 + 𝓛.w342685) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (w452882 𝓛 ⊕ w809819 𝓛) = 𝓛.k₀ + (𝓛.w392597 + (𝓛.w816339 + 𝓛.w342685)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.w376745 * 2 ^ 𝓛.l) := by simp [pow_succ]
  have w915672 : card (w076845 𝓛) = (𝓛.H + 1) * card 𝓛.w189078 + (card 𝓛.w376745 * 𝓛.b + 𝓛.w816339) := by simp
  have w905775 : card 𝓛.w836223 = 𝓛.w392597 + (𝓛.w816339 + 𝓛.w342685) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, w915672, w905775, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.w376745)]
  omega

omit V in
lemma w688017 {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end w249114

end
end w357961.v810778
