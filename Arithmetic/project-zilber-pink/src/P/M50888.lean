module
public import P.M22134
public import P.M93054

@[expose] public section

namespace w357961.v810778.w617791
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : w049791} {ι : Type}

def w468605 (y : Bool → w433119 x w → F) (t : Bool × w433119 x w → F) : Fin 4 → w433119 x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def w145402 (S : w599178 D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : w433119 x w → F)
    (f₁ : w433119 c w → F) (t₁ : w433119 (x + 1 - c) w → F) (t : Bool × w433119 x w → F) : w654877 :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def w825440 (S : w599178 D i p x w s) (h b : Bool) (z y : w433119 x w → F) (t : Bool × w433119 x w → F) : w654877 :=
  cond b (v777704 (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : w599178 D i p x w s)

lemma w216782 [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → w433119 x w → F} {f₁ : (ι → F) → w433119 c w → F} {t₁ : (ι → F) → w433119 (x + 1 - c) w → F}
    {t : (ι → F) → Bool × w433119 x w → F} (hθ : ∀ k, w843220 (θ · k)) (hy : ∀ k, w843220 (y · k)) (hf : ∀ k, w843220 (f₁ · k))
    (ht₁ : ∀ k, w843220 (t₁ · k)) (ht : ∀ k, w843220 (t · k)) :
    w892023 D i ((x + 4) * s) fun u => w145402 S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  · have hΨ : w892023 D i (s + s + s) fun v : (ι ⊕ w433119 c w) ⊕ w433119 (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.w209694 c 0 (fun k => (hθ ((), k)).w876644 _) (fun k => (hy k).w876644 _) (fun q => w843220.v910903 _) fun q => w843220.v910903 _).mul
        (S.w209694 c 1 (fun k => (hθ ((), k)).w876644 _) (fun k => (ht (false, k)).w876644 _) (fun q => w843220.v910903 _)
          fun k => (ht₁ k).w876644 _)).mul
        (S.w209694 c 3 (fun k => (hθ ((), k)).w876644 _) (fun k => (ht (true, k)).w876644 _) (fun k => (hf k).w876644 _)
          fun q => w843220.v910903 _)
    refine hΨ.v078602.v078602.mono ?_ fun u => rfl
    simp only [w433119, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.w209694 c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma w199668 (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → w433119 x w → F} {t : (ι → F) → Bool × w433119 x w → F}
    (hz : ∀ k, w843220 (z · k)) (hy : ∀ k, w843220 (y · k)) (ht : ∀ k, w843220 (t · k)) :
    w892023 D i ((x + 4) * s) fun u => w825440 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.w122306 h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (w892023.v017853 (w174327 hz hy)).mono (by simp only [w433119, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma w772238 (c : Fin (x + 1)) (y : Bool → w433119 x w → F) (t : Bool × w433119 x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, w145402 S c b θ (y b) f₁ t₁ t = hat S.P c (w468605 y t) := by
  simp only [hat, Fintype.prod_bool, w145402, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma w996656 (h : Bool) (y : Bool → w433119 x w → F) (t : Bool × w433119 x w → F) :
    ∑ z, ∏ b, w825440 S h b z (y b) t = S.G h (w468605 y t) := by
  simp only [Fintype.prod_bool, w825440, Bool.cond_true, Bool.cond_false, w967944]
  rfl

def v500975 (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def w423007 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := v777704 (v500975 c q.1 = q.2)
def w754132 (m : Bool × Fin (x + 2) → F) (σ : w681938 x w → F) : Prop := ∀ q : w681938 x w, m (q.1, q.2.1) = 0 → σ q = 0
def w642389 (c : Fin (x + 1)) (q : w433119 c w) : w681938 x w := (true, ⟨v500975 c true, q⟩)
def w479536 (c : Fin (x + 1)) (q : w433119 (x + 1 - c) w) : w681938 x w := (false, ⟨v500975 c false, q⟩)

lemma w418248 (c : Fin (x + 1)) (H : (w433119 c w → F) → (w433119 (x + 1 - c) w → F) → w654877) :
    ∑ σ : w681938 x w → F, v777704 (w754132 (w423007 c) σ) * H (fun q => σ (w642389 c q)) (fun q => σ (w479536 c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (w642389 (w := w) c) (w479536 c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [w642389, w479536] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : w681938 x w → F,
      w754132 (w423007 c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (w642389 c) (w479536 c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [w423007, w853954, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : w681938 x w → F, v777704 (∀ q, (¬ ∃ a, Sum.elim (w642389 c) (w479536 c) a = q) → σ q = 0) *
        (fun g : w433119 c w ⊕ w433119 (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (w642389 c) (w479536 c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [w279204 (key σ)]; rfl
    _ = ∑ g : w433119 c w ⊕ w433119 (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) := 
        w605539 (0 : F) _ hp fun g : w433119 c w ⊕ w433119 (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [w968454]; rfl
lemma w369785 (r : w654877) : ∑ σ : w681938 x w → F, v777704 (w754132 0 σ) * r = r := by
  calc ∑ σ : w681938 x w → F, v777704 (w754132 0 σ) * r = ∑ σ : w681938 x w → F, v777704 (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [w279204 (show w754132 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := w967944 0 fun _ => r
lemma w640637 : card (w681938 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (w433119 c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [w433119, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def w791095 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (v657578 none fun _ : Unit => Fin.last x) (w423007 c))
    fun h => Sum.elim (v657578 (some h) Fin.castSucc) 0
lemma w391584 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma w671106 : (w791095 (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [w791095, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := w391584 e
  · have h1 := congrFun e2 (true, v500975 c true)
    simp only [w423007, w841908] at h1
    have h2 := w016061.1 h1.symm
    simp only [v500975, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (w812218 e1) (by simp)
  · exact absurd (w812218 e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (w812218 e1))

def w986304 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : w433119 x w → F) (σ : w681938 x w → F) (t : Bool × w433119 x w → F) : w654877 :=
  v777704 (w550917 (fun j => u (.inl j)) θ) * v777704 (w754132 (fun j => u (.inr j)) σ) * v918387 w791095 u
    (Sum.elim (fun c => w145402 S c b (w381627 (fun _ => Fin.last x) θ) y (fun q => σ (w642389 c q)) (fun q => σ (w479536 c q)) t)
      fun h => w825440 S h b (w381627 Fin.castSucc θ) y t)

lemma w499084 {b u θ y σ t} (h : w986304 S b u θ y σ t ≠ 0) :
    w550917 (fun j => u (.inl j)) θ ∧ w754132 (fun j => u (.inr j)) σ ∧ ∃ m, u = w791095 m := by
  unfold w986304 at h
  exact ⟨w703454 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), w703454 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    w493101 (right_ne_zero_of_mul h)⟩

variable (y : Bool → w433119 x w → F) (σ : Bool → w681938 x w → F) (t : Bool × w433119 x w → F)
lemma w909596 (c) : ∑ θ, ∏ b, w986304 S b (w791095 (.inl c)) θ (y b) (σ b) t =
    (∏ b, v777704 (w754132 (w423007 c) (σ b))) *
      ∑ θ, ∏ b, w145402 S c b θ (y b) (fun q => σ b (w642389 c q)) (fun q => σ b (w479536 c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← w656708 (w := w) none he fun z => ∏ b, w145402 S c b z (y b) (fun q => σ b (w642389 c q)) (fun q => σ b (w479536 c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, w986304 S b (w791095 (.inl c)) θ (y b) (σ b) t = v777704 (w550917 (v657578 none fun _ : Unit => Fin.last x) θ) *
      v777704 (w754132 (w423007 c) (σ b)) *
        w145402 S c b (w381627 (fun _ => Fin.last x) θ) (y b) (fun q => σ b (w642389 c q)) (fun q => σ b (w479536 c q)) t := by
    intro b; rw [w986304, w139670 w671106]; rfl
  have w513829 : (v777704 (w550917 (v657578 none fun _ : Unit => Fin.last x) θ) : w654877) =
      v777704 (w550917 (v657578 none fun _ : Unit => Fin.last x) θ) * v777704 (w550917 (v657578 none fun _ : Unit => Fin.last x) θ) := by
    rw [w123454, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [w513829]
  ring
lemma w181181 (h) : ∑ θ, ∏ b, w986304 S b (w791095 (.inr h)) θ (y b) (σ b) t =
    (∏ b, v777704 (w754132 0 (σ b))) * S.G h (w468605 y t) := by
  rw [← w996656, ← w656708 (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, w825440 S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, w986304 S b (w791095 (.inr h)) θ (y b) (σ b) t = v777704 (w550917 (v657578 (some h) Fin.castSucc) θ) *
      v777704 (w754132 0 (σ b)) * w825440 S h b (w381627 Fin.castSucc θ) (y b) t := by
    intro b; rw [w986304, w139670 w671106]; rfl
  have w513829 : (v777704 (w550917 (v657578 (some h) Fin.castSucc) θ) : w654877) =
      v777704 (w550917 (v657578 (some h) Fin.castSucc) θ) * v777704 (w550917 (v657578 (some h) Fin.castSucc) θ) := by
    rw [w123454, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [w513829]
  ring

lemma w824141 (m) : ∑ θ, ∑ σ, ∏ b, w986304 S b (w791095 m) θ (y b) σ t =
    m.elim (hat S.P · (w468605 y t)) (S.G · (w468605 y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : w681938 x w → F, ∑ θ, ∏ b, w986304 S b (w791095 (.inl c)) θ (y b) σ₀ t = v777704 (w754132 (w423007 c) σ₀) *
        ∑ θ, ∏ b, w145402 S c b θ (y b) (fun q => σ₀ (w642389 c q)) (fun q => σ₀ (w479536 c q)) t := fun σ₀ => by
      rw [w909596 S y (fun _ => σ₀) t c, Fintype.prod_bool, w123454, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, w418248 c fun f t₁ => ∑ θ, ∏ b, w145402 S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← w772238]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : w681938 x w → F, ∑ θ, ∏ b, w986304 S b (w791095 (.inr h)) θ (y b) σ₀ t =
        v777704 (w754132 0 σ₀) * S.G h (w468605 y t) := fun σ₀ => by
      rw [w181181 S y (fun _ => σ₀) t h, Fintype.prod_bool, w123454, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, w369785, Sum.elim_inr]

abbrev w427601 (x w : ℕ) (h : Bool) : Bool × (w433119 x w ⊕ w681938 x w) ⊕ Bool × w433119 x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma w918230 (h : Bool) (m : Bool × Fin (x + 2) → F) :
    v468098 (w427601 x w h) 0 fun Y => ∏ b, v777704 (w754132 m fun q => Y (.inl (b, .inr q))) := by
  refine (v468098.v227210 (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine v468098.congr ((v468098.v227210 (b := fun _ => 0) fun q : w681938 x w =>
    v468098.v807956 (T := fun Y => v777704 (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (w427601 x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [w781523]; rfl

lemma w647208 (h : Bool) (c : Fin (x + 1)) : v468098 (w427601 x w h) ((x + 1 - v500975 c h) * w + w) fun Y =>
    ∑ θ, ∏ b, w145402 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (w642389 c q))))
      (fun q => Y (.inl (b, .inr (w479536 c q)))) fun q => Y (.inr q) := by
  refine (w839760 (b := (↑x + 1 - ↑↑(v500975 c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := w524225 (sd := w427601 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (w642389 c q)))
    (fun q => .inl (true, .inr (w479536 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : w433119 c w → F =>
      (w803855 (sd := w427601 x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (w479536 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (w524225 (sd := w427601 x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (w642389 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : w433119 (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine v468098.congr (((w839760 A).mul B).mono ?_) fun Y => ?_
    · simp only [v500975, Bool.cond_false, w433119, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, w145402, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : w433119 (x + 1 - c) w → F =>
      (w803855 (sd := w427601 x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (w642389 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (w524225 (sd := w427601 x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (w479536 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : w433119 c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine v468098.congr (((w839760 A).mul B).mono ?_) fun Y => ?_
    · simp only [v500975, Bool.cond_true, w433119, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, w145402, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma w054226 (h : Bool) (G : (Fin 4 → w433119 x w → F) → w654877) : v468098 (w427601 x w h) (x * w) fun Y =>
    G (w468605 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (v468098.congr (w038252 (T := fun u Y => G (w468605 (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : w433119 x w => .inr (h, q)) true (by simp [w427601])
      fun u => v468098.v807956 false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [w433119])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × w433119 x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [w427601, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma w668676 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → w433119 x w → F} {σ : (ι → F) → w681938 x w → F}
    {t : (ι → F) → Bool × w433119 x w → F} (hu : ∀ k, w843220 (u · k)) (hθ : ∀ k, w843220 (θ · k)) (hy : ∀ k, w843220 (y · k))
    (hσ : ∀ k, w843220 (σ · k)) (ht : ∀ k, w843220 (t · k)) :
    w892023 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => w986304 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((w753171 (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (w892023.v017853 (w624417 fun q : w681938 x w => w722664 (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (w877298 (s := (x + 4) * s) (w142773 := w791095) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact w216782 S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact w199668 S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := w640637 (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × w433119 c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma w425185 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => w423007 c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, w423007, w016061] at ha hb
  exact ha.symm.trans hb

private lemma w888016 {c θ y f₁ t₁ t} :
    w145402 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma w439001 {h z y t} : w825440 S h true z y t = v777704 (z = y) := (rfl)
private lemma w850930 {u θ y σ t t'} : w986304 S true u θ y σ t = w986304 S true u θ y σ t' := by
  simp only [w986304, w888016, w439001]

include S in
theorem w958269 (hs : w ≤ s) : w456176 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, w892023 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (w433119 x w ⊕ w681938 x w) ⊕ Bool × w433119 x w → F =>
      w986304 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => w668676 S hs b (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _)
      fun _ => w843220.v910903 _
  refine ⟨fun b v => w986304 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => w850930 S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change w986304 S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨w513829, hD, w097175, hmo⟩ := w499084 S hA
    refine ⟨fun j k hj => w513829 (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases w097175 with c | h <;> obtain ⟨rfl, rfl⟩ := w391584 hmo
    · exact ⟨w425185 c, by rw [w628751]; omega, by rw [w305756 none (fun _ _ _ => rfl), w628751]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [w768856], by rw [w305756 (some h) (Fin.castSucc_injective x), w768856]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (w468605 y t 0 = w468605 y t 2 ∧ w468605 y t 1 = w468605 y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (w279396 D i p _) (funext fun st => ?_)).mpr (S.w881442 (w468605 y t))
    calc _ = ∑ a, ∑ m, v777704 (w933563 a st) * ∑ θ, ∑ σ, ∏ b, w986304 S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          v777704 (w933563 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, w986304 S b u θ (y b) σ t :=
          (w968454 fun u => v777704 (w933563 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, w986304 S b u θ (y b) σ t).symm
      _ = ∑ w097175, v777704 (w933563 (fun j => w791095 w097175 (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, w986304 S b (w791095 w097175) θ (y b) σ t :=
          w972998 w671106 fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, w097175, hmo⟩ := w499084 S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨w097175, hmo⟩
      _ = ∑ c, v777704 (none = st) * hat S.P c (w468605 y t) + ∑ h, v777704 (some h = st) * S.G h (w468605 y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [w824141]
            exact congrArg (· * _) (w279204 (w042307 (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [w824141]
            exact congrArg (· * _) (w279204 (w042307 (t := some h) (e := Fin.castSucc)))
      _ = _ := w023484 st _ _
  · by_cases hu : ∃ w097175, Sum.elim a m = w791095 w097175
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := w391584 hmo
      · refine v468098.congr (((w918230 h (w423007 c)).mul (w647208 S h c)).mono ?_) fun Y =>
          w909596 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if w423007 c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (v500975 c h : ℕ) * w := by
          simp only [w423007, w016061]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine v468098.congr (((w918230 h 0).mul (w054226 h (S.G h'))).mono ?_) fun Y =>
          w181181 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine v468098.congr v468098.v665726 fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra w713276
      exact hu (w499084 S w713276).2.2

end
end w357961.v810778.w617791
