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
lemma v129527.mono (h : v129527 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : v129527 M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, w550935 c h2⟩
lemma v129527.map (h : v129527 M S ν) (g : N → α) : v129527 M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma v129527.comp (h : v129527 M S ν) (r : R → R') : v129527 M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, w609473 c (Sum.map r id)⟩
lemma v129527.const (n : N) : v129527 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    w987486 w051011 fun _ => by simp [funext_iff]⟩
lemma v129527.v361912 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, v129527 M S (ν i)) :
    v129527 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, w987486 (w624417 fun i => w609473 (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma v129527.v908891 {ν' : (R → F) → α} (h : v129527 M S ν) (h' : v129527 M' S' ν') :
    v129527 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    w987486 (w782360 (w609473 c (Sum.map id .inl)) (w609473 c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma v129527.v078602 [Fintype ι] (h : v129527 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    v129527 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => w687516 _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), w733006, by simp,
    fun ω => (w042790 (hw _ _)).symm, ?_⟩
  have k := w523590.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (w609473 c (Sum.map Sum.inl id))
    (w505707 (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => w733006 (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (w624417 fun j => w638728 (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [w843220.const _, w843220.v910903 _]
          · exact w843220.v910903 _)
        fun u => v777704 (w733006 (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (w051190 (fun _ _ => w843220.v910903 _) fun _ => w843220.v910903 _))
  refine w987486 (w550935 k ?_) fun x => w279204 ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ w042790 (hw _ _), w348184⟩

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
lemma w300739.congr (h : w300739 Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : w300739 Γ c ν' := by rwa [funext e]
lemma w300739.comp (h : w300739 Γ c ν) (r : R → R') : w300739 Γ c fun ω => ν fun i => ω (r i) := v129527.comp h r
lemma w300739.const (n : N) : w300739 Γ c fun _ : R → F => n := (v129527.const n).mono (w150855 (c := 0) zero_le) zero_le
lemma w300739.v361912 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, w300739 Γ c (ν i)) :
    w300739 Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (v129527.v361912 h).mono (by rw [← pow_mul]; exact w150855 (by nlinarith)) ((w064912 _).trans (w881320 (by nlinarith)))
lemma w300739.v908891 {ν' : (R → F) → α} (h : w300739 Γ c ν) (h' : w300739 Γ c' ν') :
    w300739 Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (v129527.v908891 h h').mono ((w029762 le_rfl le_rfl).trans (w150855 (by omega))) (w215399 le_rfl le_rfl)
lemma w300739.sum' [Fintype ι] (h : w300739 Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : w943200 z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    v129527 (2 * m) (Γ.v115716 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (v129527.v078602 h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((w215399 le_rfl ((w029762 (w029762 (w029762 (w138570 400)
    (w647501 hι (w150855 (c := 0) le_rfl))) le_rfl) (k.trans (w029762 (w138570 2) hm))).trans w016631)).trans (w881320 (by omega)))
lemma w300739.w361913 [Fintype ι] (h : w300739 Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : w943200 z c' ι) :
    w300739 Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (w150855 (c := 0) zero_le)).mono
    ((w029762 (w138570 2) le_rfl).trans (w150855 (by omega))) le_rfl
lemma w300739.v377247 (r : R) : w300739 Γ 412 fun ω => ω r :=
  (((w300739.const (c := 0) ()).w361913 (fun _ : Unit => r) (fun _ _ t => t = 1) (w943200.w220534 _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma w300739.up {n : (R → F) → ℕ} (h : w300739 Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    w300739 (Γ.up c') 0 n := by
  have := hz.out
  refine w300739.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (w943200.w220534 _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((w881320 hc).trans (by simp [v479324.up, v479324.v115716]))) (by simp [hn])
lemma w634662.v947633 {p : (R → F) → Prop} (h : w634662 Γ c ν) (hp : w300739 Γ c' p) (g : N → α) (d : α) :
    w634662 Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (w943200.w220534 _) (m := 1)
    (w150855 (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).v908891 h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((w064912 2).trans (w881320 (by omega : _ ≤ c + 2 * c' + 414)))
    ((w215399 le_rfl le_rfl).trans (w881320 (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [w634662] using this

end v900361
end
end w357961.v810778
