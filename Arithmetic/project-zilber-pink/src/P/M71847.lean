module

public import P.M73922
public import Q.M87013

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def w392221 (u : Fin n ⊕ K → F) : ℕ := w733006 fun i => u (.inl i)
def w794211 (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ w392221 u < w392221 v then u else v
def v811181 (u : Fin n ⊕ K → F) := toLex (w392221 u, Fintype.equivFin _ u)
lemma w404324 {u v : Fin n ⊕ K → F} : v811181 u = v811181 v ↔ u = v := by
  simp +contextual [v811181]

private lemma w847294 (u : Fin n ⊕ K → F) : (ofLex (v811181 u)).1 = w392221 u := rfl

private lemma w831798 {T σ : ℕ} (c : v188849 (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma w615192 {u} (l : v188849 u × Fin u) (it : v188849 u → Fin n ⊕ K → F)
    (h : ∀ p, w392221 (it p) = w392221 (it (p + l.1)) → it p = it (p + l.1)) :
    w085452 l (fun p => v811181 (it p)) = fun p => v811181 (w794211 (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [w085452, w794211]
  rcases lt_trichotomy (w392221 (it p)) (w392221 (it (p + l.1))) with e | e | e
  · have : v811181 (it p) ≤ v811181 (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : v811181 (it (p + l.1)) ≤ v811181 (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma w381184 {a : F} {p : Prop} : a = v777704 p ↔ (a = 1 ↔ p) := by
  unfold v777704; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma w460176 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : w843220 b) (hu : ∀ k, w843220 (u · k))
    (w573381 : ∀ k, w843220 (v · k)) (ho : ∀ k, w843220 (o · k)) : w516496 (13 * (n + card K + 1)) fun x =>
      v777704 ((w392221 (u x) = w392221 (v x) → u x = v x) ∧ o x = w794211 (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, w843220 (f · k)) → ∀ k,
      w843220 fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).w876644 _
  have W (j : Fin 4) : w843220 fun y : ι ⊕ Fin 4 → F => y (.inr j) := w843220.v910903 _
  have c (i : Fin 4) (t : F) :=
    w285766.w452360 n (fun k => L hu (.inl k)) (fun k => L w573381 (.inl k)) ((W 0).map fun _ => t) (W i)
  have w254759 : (0 : F) ≠ 1 := by decide
  refine w550935 (w243959 (w782360 (w782360 (w782360 (w782360
    (c 0 0) (c 1 1))
    (w722664 (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (w722664 (W 3) (hb.w876644 Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (w624417 fun k => w782360 (w782360 (w722664 (W 2) (L hu k) (L w573381 k) fun r s t => r = 1 → s = t)
      (w722664 (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (w722664 (W 3) (L ho k) (L w573381 k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![v777704 (w392221 (u x) < w392221 (v x)), v777704 (w392221 (u x) ≤ w392221 (v x)), v777704 (w392221 (u x) = w392221 (v x)),
      v777704 (b x = 0 ↔ w392221 (u x) < w392221 (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [v777704, w392221, w254759]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ w392221 (u x) < w392221 (v x)) <;> simp [v777704, w254759, w794211, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [w381184, w392221] <;> grind

lemma w052280 {T σ : ℕ} (ly : List (v188849 (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → v188849 σ → Fin n ⊕ K → F), (∀ q k, w843220 (it · q k)) → ∃ Θ : (v188849 T → ι → F) → w654877,
    w851932 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = v777704 (v424760 (fun a => (ofLex a).1) ly fun p =>
        v811181 (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (v188849 (T + σ) × Fin (T + σ))) (f : v188849 (T + σ) → Fin n ⊕ K → F) :
        v424760 (fun a => (ofLex a).1) ly fun p => v811181 (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l w222901 ih => exact ⟨fun p _ => congrArg v811181 (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [w085452, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, w797114.loc w051011, fun x _ => by simp [hP, w147641]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, w797114.loc w051011, fun x _ => by simp [v424760, w147641]⟩
  | cons l w222901 ih =>
    intro ι ad it w571671
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ v188849 σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => w843220.v910903 _
    obtain ⟨l1, w079641⟩ := l
    have : Nonempty (v188849 T × (ι ⊕ v188849 σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : v188849 σ) : w843220 fun y : v188849 T × (ι ⊕ v188849 σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q w079641 := by
      induction w079641 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [w843220.v910903 _, w843220.const _]
    set a : v188849 T := fun i => l1 (i.castAdd σ)
    set a' : v188849 σ := fun i => l1 (i.natAdd T)
    refine ⟨_, w797114.mono (w256543 (w203413 (w599661 (w613196 fun q => w460176 (hb q)
      (fun k => (w571671 q k).w876644 fun i => (0, .inl i))
      (fun k => (w571671 (q + a') k).w876644 fun i => (a, .inl i))
      fun k => w843220.v910903 (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (v188849 σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← w935483, ← w807731]
    refine w285766.w963056 (fun g r => w794211 (Fin.append g r.1 w079641 = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : v188849 T) (q : v188849 σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [v424760, w847294, w404324, w831798, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, w615192 (l1, w079641)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem w510492 : w624761 := by
  intro ι J w613442 Kv _ _ _ σ T ad tag val w513829 ht w573381
  rcases isEmpty_or_nonempty J with w632629 | w632629
  · exact ⟨_, w797114.loc w051011, fun x _ => by simp [w147641]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := v188849 τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : v188849 τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, w331628, hs⟩ := w105355.w178139 (T + τ)
  obtain ⟨Θ, hΘ, w872913⟩ := w052280 (n := card w613442) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin w613442).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, w573381 _ _]
  refine ⟨Θ, w797114.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      w331628.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow w513829; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card w613442 + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card w613442 + card Kv + 1))]
  rw [w872913 x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine w279204 ?_
  simp only [w847294, w404324, w392221, Sum.elim_inl, w323031.eq_iff, w831798,
    (Fintype.equivFin w613442).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem w481929 : w321537 := by
  intro ι J w613442 Kv _ _ _ σ tag val w513829 ht w573381
  obtain ⟨Θ, hΘ, e⟩ := w510492 ι J w613442 Kv σ 0 Fin.elim0 tag val w513829 ht w573381
  refine w550935 (w987486 (w609473 (w296704 hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end w357961.v810778
