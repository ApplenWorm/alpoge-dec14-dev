module
public import P.M21355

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

namespace w333723

def w830936 : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def w744003 : Fin 4 → Bool := ![false, false, true, true]
lemma w302004 : ∀ s, w055375 (w830936 s) (w744003 s) = s := by
  decide
lemma w984528 : ∀ v b, w744003 (w055375 v b) = b := by
  decide

section w628259
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def w581457 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = v844889 (m none · = 1) d k) ∧ ∀ b j, u b j = v844889 (m (some b) · = 1) d (ε b j)

lemma w911714 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (v777704 (∀ v, w581457 ε m (d v) L fun b => u (w055375 v b)) : w654877) =
      v777704 (v542655 m d) := by
  rw [← Fintype.sum_prod_type']
  refine w828571 (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, w581457 ε m (d v) p.1 fun b => p.2 (w055375 v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' w573381
    · exact (w434752 (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change w055375 v b = w055375 v' b at w573381
      refine (w434752 (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [w573381] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => v844889 (m none · = 1) (d 0) k,
      fun s j => v844889 (m (some (w744003 s)) · = 1) (d (w830936 s)) (ε (w744003 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (w434752 (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := w302004 (w055375 v b)
      simp only [w984528] at hs ⊢
      exact (w434752 (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (w830936 s)).2 (w744003 s) j
      simpa only [w302004] using this

lemma w316349 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → w654877) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, v777704 (w581457 ε m d L fun b => u (w055375 v b)) * T v d =
      ∑ d : Fin 4 → J → F, v777704 (v542655 m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (v777704 (w581457 ε m d L fun b => u (w055375 v b)) : w654877) * T v d =
        ∑ d : Fin 4 → J → F, v777704 (∀ v, w581457 ε m (d v) L fun b => u (w055375 v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← w763400]
    simp only [Finset.prod_mul_distrib, w781523]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← w911714 ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end w628259

def v485645 (x w : ℕ) (b : Bool) : w433119 x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma w082797 {x w : ℕ} (j : w433119 x w) : (v485645 x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma w346309 {x w : ℕ} (j : w433119 x w) : (v485645 x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def w263970 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma w263970.v584265 {w c c' P : ℕ} (h : w263970 w c P) (h' : w263970 w c' P) : c = c' := by
  have key : ∀ {a b}, w263970 w a P → w263970 w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma w288702 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (v777704 (w263970 w c P) : w654877) = 1 := by
  rw [w828571 (p := True) (fun _ _ => trivial), w841908]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : w263970 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.v584265 hc)⟩

namespace w911996
variable {E w227138 Y w865836 w688233 : Type} [Fintype E] [Fintype w865836] [Fintype w227138] [Fintype w688233] (S : w911996 (w688233 → F) E w227138 Y)
  {x w N : ℕ} (i : ℕ) (Q : w227138 → ℕ → Prop) (q : w865836 × w688233 ⊕ Fin N ↪ Fin w)

def w780036 (c : ℕ) (v : Fin 4) (cd : w865836 → w688233 → F) (L : Fin N → F) (y : w865836 → Y → F) (u : Bool → w433119 (x + 1) w → F) :
    w654877 := v777704 (S.w123946 Q cd ∧ w263970 w c (wt (S.w142773 cd (some false)))) *
  ∑ d : w865836 × E → F, v777704 (w581457 (v485645 (x + 1) w) (S.w142773 cd) d L u) * S.v042171 i v cd y d

def ring (e : w865836 × Y → w433119 x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) : w654877 :=
  v777704 (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.w780036 i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : w865836 × Y → w433119 x w}
lemma w878773 {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → w263970 w c (wt (S.w142773 (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (w703454 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).v584265 hc)

lemma w689623 (hm : ∀ cd : w865836 → w688233 → F, wt (S.w142773 cd (some false)) + wt (S.w142773 cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := w703454 (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((w703454 (left_ne_zero_of_mul hd)).2 b j).trans (w438174 ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [w082797]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [w346309]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma w875219 (hw : 0 < w)
    (hm : ∀ cd : w865836 → w688233 → F, wt (S.w142773 cd (some false)) + wt (S.w142773 cd (some true)) ≤ x * w)
    (hN : ∀ cd : w865836 → w688233 → F, S.w123946 Q cd → wt (S.w142773 cd none) ≤ N) (X : Fin 4 × w433119 x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → w433119 (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (w055375 v p.1) p.2)) =
    S.v333374 i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → w433119 (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (w055375 v p.1) p.2)) =
        v777704 (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (v777704 (S.w123946 Q (fun b k => θ (q (.inl (b, k)))) ∧
              w263970 w c (wt (S.w142773 (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, v777704 (w581457 (v485645 (x + 1) w)
              (S.w142773 fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (w055375 v b)) *
                S.v042171 i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [w911996.ring, w911996.w780036, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, w781523, forall_const]
  have key : ∀ cd : w865836 → w688233 → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      v777704 (S.w123946 Q cd ∧ w263970 w c (wt (S.w142773 cd (some false)))) *
        ∑ u : Fin 4 → w433119 (x + 1) w → F, ∏ v, ∑ d, v777704 (w581457 (v485645 (x + 1) w) (S.w142773 cd) d L
          fun b => u (w055375 v b)) * S.v042171 i v cd (fun b r => X (v, e (b, r))) d =
      v777704 (S.w123946 Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.w123946 Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.w142773 cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [w147641 hA, one_mul, w137522, ← w316349 (v485645 (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [w288702 hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, w864118, zero_mul, Finset.sum_const_zero]
  rw [w911996.v333374, ← (Equiv.curry w865836 w688233 F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => w605539 (K := w654877) (0 : F) q q.injective fun a =>
    v777704 (S.w123946 Q (fun b k => a (.inl (b, k))) ∧ w263970 w c (wt (S.w142773 (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → w433119 (x + 1) w → F, ∏ v, ∑ d, v777704 (w581457 (v485645 (x + 1) w) (S.w142773 fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (w055375 v b)) *
          S.v042171 i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, w968454]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma w984348 [V : Val] (hS : S.w131981 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card w865836 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (w865836 × E) + (x + 1) * w ≤ Z) (h4 : card (w865836 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    w516496 (10 ^ 6 * (card w227138 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), w843220 fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := w624417 (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w)
      w722664 l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := w782360
    (w199947 hS (cd := fun (y : Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (w678261 (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (w000793 (a := fun (z : (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w) ⊕ w865836 × E → F) p => z (.inr p))
        (fun p => lit _) (w263970 w c)))
  have w042049 := w678261 (hS.mask none)
    (cd := fun (z : (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w) ⊕ w865836 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (w966565 (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have w182631 := w624417 (J := Bool) fun b => w678261 (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w) ⊕ w865836 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (w966565 (v485645 (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have w682313 := w936706 hS
    (cd := fun (z : (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w) ⊕ w865836 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine w516496.mono (p1.mul (p2.mul (w481191 ((w782360 w042049 w182631).mul w682313)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 w042049 w182631 w682313
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have w560602 := Nat.mul_le_mul_left (card w227138 + 1) (h1.trans a3)
  have w531508 : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have w142267 := Nat.zero_le (card w227138 * Z * T)
  linarith
end w911996
end w333723
end
end w357961.v810778
