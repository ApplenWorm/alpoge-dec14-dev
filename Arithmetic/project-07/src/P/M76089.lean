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
lemma w302004 : ∀ s, w055375 (w830936 s) (w744003 s) = s := by decide
lemma w984528 : ∀ v b, w744003 (w055375 v b) = b := by decide

section w628259
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def w581457 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = v844889 (m none · = 1) d k) ∧ ∀ b j, u b j = v844889 (m (some b) · = 1) d (ε b j)

lemma w911714 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (v777704 (∀ v, w581457 ε m (d v) L fun b => u (w055375 v b)) : w654877) =
      v777704 (v542655 m d) := by
  rw [← Fintype.sum_prod_type']
  refine w828571 (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => v844889 (m none · = 1) (d 0) k,
    fun s j => v844889 (m (some (w744003 s)) · = 1) (d (w830936 s)) (ε (w744003 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (w434752 (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (w434752 (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : w055375 v b = w055375 v' b)).trans ((h v').2 b k)
  · exact (w434752 (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [w984528]
    refine (w434752 (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := w302004 (w055375 v b)
    rwa [w984528] at this
  · have := (ha (w830936 s)).2 (w744003 s) j
    simpa only [w302004] using this

lemma w316349 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → w654877) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, v777704 (w581457 ε m d L fun b => u (w055375 v b)) * T v d =
      ∑ d : Fin 4 → J → F, v777704 (v542655 m d) * ∏ v, T v (d v) := by
  simp only [← w763400, prod_mul_distrib, w781523, ← w911714 ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end w628259

def v485645 (x w : ℕ) (b : Bool) : w433119 x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma w082797 {x w : ℕ} (j : w433119 x w) : (v485645 x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma w346309 {x w : ℕ} (j : w433119 x w) : (v485645 x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def w263970 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma w263970.v584265 {w c c' P : ℕ} (h : w263970 w c P) (h' : w263970 w c' P) : c = c' := by
  have k : ∀ {a b}, w263970 w a P → w263970 w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma w288702 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (v777704 (w263970 w c P) : w654877) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (w828571 (p := True) (fun _ _ => trivial) fun _ => ?_).trans w841908
  have hc : w263970 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.v584265 hc)⟩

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
  have k := (w703454 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (w703454 (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.v584265 k')

lemma w689623 (hm : ∀ cd : w865836 → w688233 → F, wt (S.w142773 cd (some false)) + wt (S.w142773 cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (w703454 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((w703454 (left_ne_zero_of_mul hd)).2 b j).trans (w438174 ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [w082797, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [w346309]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma w875219 (hw : 0 < w)
    (hm : ∀ cd : w865836 → w688233 → F, wt (S.w142773 cd (some false)) + wt (S.w142773 cd (some true)) ≤ x * w)
    (hN : ∀ cd : w865836 → w688233 → F, S.w123946 Q cd → wt (S.w142773 cd none) ≤ N) (X : Fin 4 × w433119 x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → w433119 (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (w055375 v p.1) p.2)) =
    S.v333374 i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (v777704 p : w654877) = v777704 p := fun p => by rw [w781523]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => w605539 0 q q.injective fun a => ∑ u : Fin 4 → w433119 (x + 1) w → F, ∏ v,
    S.w780036 i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (w055375 v b) j, sum_comm, w968454, v333374, ← w058609]
  refine sum_congr rfl fun cd _ => ?_
  simp only [w780036, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← w123454]
  by_cases hA : S.w123946 Q fun b k => cd (b, k)
  swap
  · simp only [w689352 hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [w288702 hw (by omega), mul_one, w137522, w316349 _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma w984348 [V : Val] (hS : S.w131981 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card w865836 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (w865836 × E) + (x + 1) * w ≤ Z) (h4 : card (w865836 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    w516496 (10 ^ 6 * (card w227138 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w
  let cd : (ι → F) → w865836 → w688233 → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, w843220 (cd · b k) := fun _ _ => w843220.v910903 _
  have w424676 : ∀ b k, w843220 fun y : ι ⊕ w865836 × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).w876644 Sum.inl
  have p1 := w624417 fun k : Fin w => w722664 (ι := ι) (w843220.v910903 (.inl k)) (w843220.v910903 (.inl k)) (w843220.v910903 (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := w782360 (w199947 hS lc Q) (w678261 (hS.mask (some false)) lc
    (w000793 (a := fun y p => y (.inr p)) (fun _ => w843220.v910903 _) (w263970 w c)))
  have w042049 := w678261 (hS.mask none) w424676 (w966565 (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _)
  have w182631 := w624417 fun b : Bool => w678261 (hS.mask (some b)) w424676 (w966565 (v485645 (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _)
  have w682313 := w936706 hS w424676 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => w843220.v910903 _) fun _ => w843220.v910903 _
  refine w550935 (p1.mul (p2.mul (w481191 ((w782360 w042049 w182631).mul w682313)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have w560602 : (card w227138 + 1) * (card w865836 + 1) ≤ (card w227138 + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 w560602 ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card w227138) 1 U] at *
  omega
end w911996
end w333723
end
end w357961.v810778
