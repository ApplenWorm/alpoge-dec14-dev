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
  swap
  · exact (S.w209694 c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ w433119 c w) ⊕ w433119 (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : w433119 c w, w843220 fun u : κ → F => u (.inl (.inr q)) := fun _ => .v910903 _
  have v1 : ∀ q : w433119 (x + 1 - c) w, w843220 fun u : κ → F => u (.inr q) := fun _ => .v910903 _
  refine (((S.w209694 c 0 (fun k => (hθ ((), k)).w876644 r) (fun k => (hy k).w876644 r) v0 v1).mul
    (S.w209694 c 1 (fun k => (hθ ((), k)).w876644 r) (fun k => (ht (false, k)).w876644 r) v0 fun k => (ht₁ k).w876644 r)).mul
    (S.w209694 c 3 (fun k => (hθ ((), k)).w876644 r) (fun k => (ht (true, k)).w876644 r) (fun k => (hf k).w876644 r)
      v1)).v078602.v078602.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma w199668 (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → w433119 x w → F} {t : (ι → F) → Bool × w433119 x w → F}
    (hz : ∀ k, w843220 (z · k)) (hy : ∀ k, w843220 (y · k)) (ht : ∀ k, w843220 (t · k)) :
    w892023 D i ((x + 4) * s) fun u => w825440 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.w122306 h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (w892023.v017853 (w174327 hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma w772238 (c : Fin (x + 1)) (y : Bool → w433119 x w → F) (t : Bool × w433119 x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, w145402 S c b θ (y b) f₁ t₁ t = hat S.P c (w468605 y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, w145402, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma w996656 (h : Bool) (y : Bool → w433119 x w → F) (t : Bool × w433119 x w → F) :
    ∑ z, ∏ b, w825440 S h b z (y b) t = S.G h (w468605 y t) := by
  simp only [Fintype.prod_bool, w825440, cond, w967944]
  rfl

def v500975 (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def w423007 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := v777704 (v500975 c q.1 = q.2)
def w754132 (m : Bool × Fin (x + 2) → F) (σ : w681938 x w → F) : Prop := ∀ q : w681938 x w, m (q.1, q.2.1) = 0 → σ q = 0
def w642389 (c : Fin (x + 1)) (q : w433119 c w) : w681938 x w := (true, ⟨v500975 c true, q⟩)
def w479536 (c : Fin (x + 1)) (q : w433119 (x + 1 - c) w) : w681938 x w := (false, ⟨v500975 c false, q⟩)

lemma w418248 (c : Fin (x + 1)) (H : (w433119 c w → F) → (w433119 (x + 1 - c) w → F) → w654877) :
    ∑ σ : w681938 x w → F, v777704 (w754132 (w423007 c) σ) * H (fun q => σ (w642389 c q)) (fun q => σ (w479536 c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (w642389 c) (w479536 c) : _ → w681938 x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := w605539 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [w968454] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (w279204 (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (w853954.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma w369785 (r : w654877) : ∑ σ : w681938 x w → F, v777704 (w754132 0 σ) * r = r := by
  simp only [w754132, Pi.zero_apply, forall_const, ← funext_iff, w967944]
lemma w640637 : card (w681938 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def w791095 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (v657578 none fun _ : Unit => Fin.last x) (w423007 c))
    fun h => Sum.elim (v657578 (some h) Fin.castSucc) 0
lemma w391584 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma w671106 : (w791095 (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := w016061.1 ((congrFun (w391584 k).2 (true, v500975 c true)).symm.trans (w147641 rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases w812218 (w391584 k).1
  · cases w812218 (w391584 k).1
  · cases w812218 (w391584 k).1; rfl

def w986304 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : w433119 x w → F) (σ : w681938 x w → F) (t : Bool × w433119 x w → F) : w654877 :=
  v777704 (w550917 (fun j => u (.inl j)) θ) * v777704 (w754132 (fun j => u (.inr j)) σ) * v918387 w791095 u
    (Sum.elim (fun c => w145402 S c b (w381627 (fun _ => Fin.last x) θ) y (fun q => σ (w642389 c q)) (fun q => σ (w479536 c q)) t)
      fun h => w825440 S h b (w381627 Fin.castSucc θ) y t)

lemma w499084 {b u θ y σ t} (h : w986304 S b u θ y σ t ≠ 0) :
    w550917 (fun j => u (.inl j)) θ ∧ w754132 (fun j => u (.inr j)) σ ∧ ∃ m, u = w791095 m :=
  ⟨w703454 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), w703454 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    w493101 (right_ne_zero_of_mul h)⟩

variable (y : Bool → w433119 x w → F) (σ : Bool → w681938 x w → F) (t : Bool × w433119 x w → F)
lemma w909596 (c) : ∑ θ, ∏ b, w986304 S b (w791095 (.inl c)) θ (y b) (σ b) t =
    (∏ b, v777704 (w754132 (w423007 c) (σ b))) *
      ∑ θ, ∏ b, w145402 S c b θ (y b) (fun q => σ b (w642389 c q)) (fun q => σ b (w479536 c q)) t := by
  rw [← w656708 (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [w986304, w139670 w671106, prod_mul_distrib, w781523 (X := Bool) fun _ => w550917 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma w181181 (h) : ∑ θ, ∏ b, w986304 S b (w791095 (.inr h)) θ (y b) (σ b) t =
    (∏ b, v777704 (w754132 0 (σ b))) * S.G h (w468605 y t) := by
  rw [← w996656, ← w656708 (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [w986304, w139670 w671106, prod_mul_distrib, w781523 (X := Bool) fun _ => w550917 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma w824141 (m) : ∑ θ, ∑ σ, ∏ b, w986304 S b (w791095 m) θ (y b) σ t =
    m.elim (hat S.P · (w468605 y t)) (S.G · (w468605 y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [w909596 S y (fun _ => _), w781523, forall_const]
    rw [w418248 c fun f₁ t₁ => ∑ θ, ∏ b, w145402 S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← w772238]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [w181181 S y (fun _ => _), w781523, forall_const, w369785, Sum.elim_inr]

abbrev w427601 (x w : ℕ) (h : Bool) : Bool × (w433119 x w ⊕ w681938 x w) ⊕ Bool × w433119 x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma w918230 (h : Bool) (m : Bool × Fin (x + 2) → F) :
    v468098 (w427601 x w h) 0 fun Y => ∏ b, v777704 (w754132 m fun q => Y (.inl (b, .inr q))) :=
  ((v468098.v227210 fun b => v468098.v227210 fun q : w681938 x w => w671581 (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => v777704 (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [w781523, w754132]

lemma w647208 (h : Bool) (c : Fin (x + 1)) : v468098 (w427601 x w h) ((x + 1 - v500975 c h) * w + w) fun Y =>
    ∑ θ, ∏ b, w145402 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (w642389 c q))))
      (fun q => Y (.inl (b, .inr (w479536 c q)))) fun q => Y (.inr q) := by
  refine (w839760 (b := (x + 1 - v500975 c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have w475049 := w524225 (sd := w427601 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (w642389 c q)))
    (fun q => .inl (true, .inr (w479536 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have w456038 := fun f₀ => w803855 (sd := w427601 x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (w479536 c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have w049066 := fun f₀ => w524225 (sd := w427601 x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (w642389 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((w475049.mul (w839760 fun f₀ => (w456038 f₀).mul (w049066 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [v500975, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have w303567 := fun t₀ => w803855 (sd := w427601 x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (w642389 c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have w122741 := fun t₀ => w524225 (sd := w427601 x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (w479536 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((w475049.mul (w839760 fun t₀ => (w122741 t₀).mul (w303567 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [v500975, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma w054226 (h : Bool) (G : (Fin 4 → w433119 x w → F) → w654877) : v468098 (w427601 x w h) (x * w) fun Y =>
    G (w468605 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (w433119 x w → F) → (Bool × w433119 x w → F) → (w433119 x w → F) → w654877) =>
    (w038252 (sd := w427601 x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      w803855 (fun q : Bool × w433119 x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma w668676 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → w433119 x w → F} {σ : (ι → F) → w681938 x w → F}
    {t : (ι → F) → Bool × w433119 x w → F} (hu : ∀ k, w843220 (u · k)) (hθ : ∀ k, w843220 (θ · k)) (hy : ∀ k, w843220 (y · k))
    (hσ : ∀ k, w843220 (σ · k)) (ht : ∀ k, w843220 (t · k)) :
    w892023 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => w986304 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((w753171 (fun j => hu (.inl j)) hθ).mul (w892023.v017853 (w624417 fun q : w681938 x w =>
    w722664 (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (w877298 (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [w216782 S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      w199668 S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (w640637 (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (w681938 x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma w425185 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => w423007 c (h, c')) ≤ 1 := by
  simp [wt, w423007, w016061, filter_eq]

private lemma w888016 {c θ y f₁ t₁ t} :
    w145402 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma w439001 {h z y t} : w825440 S h true z y t = v777704 (z = y) := (rfl)
private lemma w850930 {u θ y σ t t'} : w986304 S true u θ y σ t = w986304 S true u θ y σ t' := by
  simp only [w986304, w888016, w439001]

include S in
theorem w958269 (hs : w ≤ s) : w456176 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have w917848 := fun b => w668676 S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .v910903 _) (fun _ => .v910903 _)
    (fun _ => .v910903 _) (fun _ => .v910903 _) fun _ => .v910903 _
  refine ⟨_, fun b => (w917848 b).1, fun b => (w917848 b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact w850930 S
  · obtain ⟨h1, h2, n, e⟩ := w499084 S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := w391584 e
    · simp [w425185, w628751, w305756 none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [w305756 _ (Fin.castSucc_injective x), w768856]
  · have := S.w881442 (w468605 y t)
    convert this using 1
    · simp [w468605, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (w968454 fun u => v777704 (w933563 (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, w986304 S b u θ (y b) σ t).symm.trans ?_
      rw [w972998 w671106 fun u h => ?_]
      · simp only [w824141, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [w791095, Sum.elim_inl, Sum.elim_inr, w042307, w023484]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (w499084 S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = w791095 n
    swap
    · refine v468098.v665726.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (w499084 S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := w391584 e
    · refine (((w918230 h _).mul (w647208 S h c)).mono (le_of_eq ?_)).congr fun Y => w909596 S ..
      simp only [w423007, w016061, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((w918230 h _).mul (w054226 h (S.G h'))).mono ?_).congr fun Y => w181181 S ..
      simp

end
end w357961.v810778.w617791
