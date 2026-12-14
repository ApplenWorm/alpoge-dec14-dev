module

public import P.M76094
public import P.M42219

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
attribute [local instance] Val.v509967
structure w988684 (l : ℕ) where
  w227138 : Type
  w574571 : w227138 → Type
  [w674330 : Fintype w227138] [w399631 : ∀ k, Fintype (w574571 k)]
  base : ∀ k, (w574571 k → w689164 l) → w654877
attribute [instance] w988684.w674330 w988684.w399631
def w988684.w588642 {l} (𝓜 : w988684 l) (Λ : Type) (f : (Λ → w689164 l) → w654877) : Prop :=
  ∃ (k : 𝓜.w227138) (arg : 𝓜.w574571 k → Option Λ) (sh : 𝓜.w574571 k → v188849 l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def w603024 {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ w523590 S μ
def v795985 {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace v900361
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def v129527 (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ w523590 S μ
lemma v129527.mono (h : v129527 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : v129527 M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, w550935 c h2⟩
lemma v129527.map (h : v129527 M S ν) (g : N → α) : v129527 M S fun ω => g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω => congrArg g (b ω), c⟩
lemma v129527.comp (h : v129527 M S ν) (r : R → R') : v129527 M S fun ω => ν fun i => ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω => μ fun j => ω (r j), dec, a, fun _ => b _, w609473 c (Sum.map r id)⟩
lemma v129527.const (n : N) : v129527 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => nofun, fun _ => n, by simp, fun _ => rfl,
    w987486 w051011 fun _ => w147641 (funext nofun)⟩
lemma v129527.v361912 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, v129527 M S (ν i)) :
    v129527 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  unfold v129527 at h; choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun b i => dec i fun a => b ⟨i, a⟩,
    ?_, fun ω => funext fun i => h2 i ω, ?_⟩
  · rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
    exact (prod_le_pow_card _ _ _ fun i _ => h1 i).trans_eq (by simp)
  · refine w987486 (w624417 fun i => w609473 (h3 i) (Sum.map id (Sigma.mk i))) fun x => w279204 ?_
    simp [funext_iff, Sigma.forall]
lemma v129527.v908891 {ν' : (R → F) → α} (h : v129527 M S ν) (h' : v129527 M' S' ν') :
    v129527 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  obtain ⟨I', _, μ', w952105, w860464, h2', w977972⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω),
    fun b => (dec (b ∘ Sum.inl), w952105 (b ∘ Sum.inr)), ?_, fun ω => Prod.ext (h2 ω) (h2' ω), ?_⟩
  · rw [Fintype.card_sum, pow_add]; exact Nat.mul_le_mul h1 w860464
  · exact w987486 (w782360 (w609473 h3 (Sum.map id Sum.inl)) (w609473 w977972 (Sum.map id Sum.inr)))
      fun x =>
      w279204 (by simp [funext_iff, Sum.forall])
lemma v129527.v078602 [Fintype ι] (h : v129527 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    v129527 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  refine ⟨Fin (w + 1), inferInstance, _, w733006, by simp, fun ω => (w042790 (hw _ _)).symm, ?_⟩
  have hg : w523590 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (Sum.inl i) :=
    w609473 hμ (Sum.map Sum.inl id)
  have w573381 (x : (R ⊕ Fin (w + 1)) ⊕ I → F) j :
      f j (dec fun i => x (Sum.inr i)) ((r j).elim 0 fun i => x (Sum.inl (Sum.inl i))) <
        2 ^ (w + 1) :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw _ fun _ => _)
  refine w987486 (w550935 (w523590.use hg <| w505707 (G := ι) w573381
    (p := fun x V => w733006 (fun k => x (Sum.inl (Sum.inr k))) = ∑ j, V j)
    (w624417 fun j => w638728 (K := Option (I ⊕ Fin (w + 1)))
      (g := fun y k => k.elim ((r j).elim 0 fun i => y (Sum.inl (Sum.inl (Sum.inl i))))
        (Sum.elim (fun i => y (Sum.inl (Sum.inr i))) fun k => y (Sum.inr (j, k))))
      (by rintro (_ | _ | _) <;> (try cases r j) <;> first | exact w843220.v910903 _ | exact w843220.const 0)
      fun z => v777704 (w733006 (fun k => z (some (Sum.inr k))) =
        f j (dec fun i => z (some (Sum.inl i))) (z none)))
    (w051190 (fun _ _ => w843220.v910903 _) fun _ => w843220.v910903 _)) ?_) fun x => ?_
  · have h1 := Nat.lt_two_pow_self (n := card I)
    have h2 := Nat.lt_two_pow_self (n := w + 1)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_add]
    generalize 2 ^ card I = a at *; generalize 2 ^ (w + 1) = t at *; generalize card ι = n
    have := Nat.le_mul_of_pos_left t (show 0 < M by omega)
    nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hI), Nat.mul_le_mul_left n this,
      Nat.mul_le_mul_left n h2, Nat.le_mul_of_pos_right M (show 0 < t by omega)]
  · simp only [hν]
    exact w279204 ⟨fun e => (congrArg w733006 e).trans (w042790 (hw _ _)), w348184⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : v479324 (Fin z) z}
lemma w881320 (h : c ≤ c') : Γ.v115716 c ≤ Γ.v115716 c' := w813017 h
lemma w064912 (n) : n * Γ.v115716 c ≤ Γ.v115716 (n + c) := w977174 n
lemma w215399 {a b} (h : a ≤ Γ.v115716 c) (h' : b ≤ Γ.v115716 c') : a + b ≤ Γ.v115716 (2 + (c + c')) := w962835 h h'
lemma w016631 : z ^ c ≤ Γ.v115716 c := w678616
def w300739 (Γ : v479324 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := v129527 (z ^ (c + 2)) (Γ.v115716 c) ν
def w634662 (Γ : v479324 (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := v129527 (Γ.v115716 c) (Γ.v115716 c) ν
lemma w300739.mono (h : w300739 Γ c ν) (hc : c ≤ c') : w300739 Γ c' ν := v129527.mono h (w150855 (by omega)) (w881320 hc)
lemma w634662.mono (h : w634662 Γ c ν) (hc : c ≤ c') : w634662 Γ c' ν := v129527.mono h (w881320 hc) (w881320 hc)
lemma w300739.w138154 (h : w300739 Γ c ν) : w634662 Γ (c + 2) ν := v129527.mono h w016631 (w881320 (by omega))
lemma w634662.up (h : w634662 Γ c ν) : w634662 (Γ.up c) 0 ν :=
  v129527.mono h (by simp [v479324.up, v479324.v115716]) (by simp [v479324.up, v479324.v115716])
lemma w300739.map (h : w300739 Γ c ν) (g : N → α) : w300739 Γ c fun ω => g (ν ω) := v129527.map h g
lemma w300739.congr (h : w300739 Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : w300739 Γ c ν' := by
  rwa [show ν' = ν from funext e]
lemma w300739.comp (h : w300739 Γ c ν) (r : R → R') : w300739 Γ c fun ω => ν fun i => ω (r i) := v129527.comp h r
lemma w300739.const (n : N) : w300739 Γ c fun _ : R → F => n :=
  (v129527.const n).mono (Nat.one_le_pow _ _ (by have := hz.out; omega)) (Nat.zero_le _)
lemma w300739.v361912 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, w300739 Γ c (ν i)) :
    w300739 Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (v129527.v361912 h).mono (by rw [← pow_mul]; exact w150855 (by nlinarith)) ((w064912 _).trans (w881320 (by nlinarith)))
lemma w300739.v908891 {ν' : (R → F) → α} (h : w300739 Γ c ν) (h' : w300739 Γ c' ν') :
    w300739 Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (v129527.v908891 h h').mono (by rw [← pow_add]; exact w150855 (by omega)) (w215399 le_rfl le_rfl)
lemma w300739.sum' [Fintype ι] (h : w300739 Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : w943200 z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    v129527 (2 * m) (Γ.v115716 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
    have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  exact (v129527.v078602 h r f (Nat.log 2 m) fun n b =>
    (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)).mono h2 <|
    (w215399 le_rfl ((w029762 (w029762 (w029762 (w138570 400) (w647501 hι (pow_zero z).ge)) le_rfl)
    (h2.trans (w029762 (w138570 2) hm))).trans w016631)).trans (w881320 (by omega))
lemma w300739.w361913 [Fintype ι] (h : w300739 Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : w943200 z c' ι) :
    w300739 Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} :=
  w300739.congr ((h.sum' (fun j => some (r j)) (fun j n b => if p j n b then 1 else 0) hι le_rfl
    (fun n b => by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((w029762 (w138570 2) le_rfl).trans (w150855 (by omega))) le_rfl) fun _ => card_filter _ _
lemma w300739.v377247 (r : R) : w300739 Γ 412 fun ω => ω r := by
  refine w300739.congr ((((w300739.const (c := 0) ()).w361913 (c' := 0) (fun _ : Unit => r)
    (fun _ _ t => t = 1) (by simp [w943200])).map fun k : ℕ => (k : F)).mono (by omega)) fun ω => ?_
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (ω r) with e | e <;> simp [e]
lemma w300739.up {n : (R → F) → ℕ} (h : w300739 Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    w300739 (Γ.up c') 0 n := by
  have := hz.out
  refine w300739.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit => none) (fun _ k _ => min k z)
    (by simp [w943200]; omega) (by simp) (by simp) (by omega)).mono (by rw [zero_add, sq]; nlinarith)
    ((w881320 (by omega)).trans (by simp [v479324.up, v479324.v115716]))) fun ω => by simp [min_eq_left (hn ω)]
lemma w634662.v947633 {p : (R → F) → Prop} (h : w634662 Γ c ν) (hp : w300739 Γ c' p) (g : N → α) (d : α) :
    w634662 Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit => none) (fun _ q _ => if q then 1 else 0)
    (by simp [w943200])
    (by simp) (fun q _ => by by_cases hq : q <;> simp [hq]) one_pos
  rw [show (fun ω => if p ω then g (ν ω) else d) = fun ω =>
    if (∑ _ : Unit, if p ω then 1 else 0) = 1 then g (ν ω) else d from
    funext fun ω => by simp]
  exact ((hs.v908891 h).map fun q => if q.1 = 1 then g q.2 else d).mono
    ((w064912 2).trans (w881320 (by omega)))
    ((w215399 le_rfl le_rfl).trans (w881320 (by omega)))

end v900361
end
end w357961.v810778
