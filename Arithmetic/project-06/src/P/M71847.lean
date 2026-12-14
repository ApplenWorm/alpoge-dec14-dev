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
lemma w404324 {u v : Fin n ⊕ K → F} : v811181 u = v811181 v ↔ u = v :=
  ⟨fun h => by simpa [v811181] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma w615192 {u} (l : v188849 u × Fin u) (it : v188849 u → Fin n ⊕ K → F)
    (h : ∀ p, w392221 (it p) = w392221 (it (p + l.1)) → it p = it (p + l.1)) :
    w085452 l (fun p => v811181 (it p)) = fun p => v811181 (w794211 (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [w085452, w794211]
  rcases lt_trichotomy (w392221 (it p)) (w392221 (it (p + l.1))) with k | k | k
  · have : v811181 (it p) ≤ v811181 (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : v811181 (it (p + l.1)) ≤ v811181 (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ w392221 (it p) < w392221 (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma w381184 {a : F} {p : Prop} : a = v777704 p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, w200800]⟩

lemma w460176 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : w843220 b) (hu : ∀ k, w843220 (u · k))
    (w573381 : ∀ k, w843220 (v · k)) (ho : ∀ k, w843220 (o · k)) : w516496 (13 * (n + card K + 1)) fun x =>
      v777704 ((w392221 (u x) = w392221 (v x) → u x = v x) ∧ o x = w794211 (b x = 0) (u x) (v x)) := by
  have w : ∀ t, w843220 fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => w843220.v910903 _
  have c := fun (c : F) t => v810778.w285766.w452360 n (fun i => (hu (.inl i)).w876644 Sum.inl)
    (fun i => (w573381 (.inl i)).w876644 Sum.inl) (w843220.const c) (w t)
  refine w550935 (w243959 (w782360 (w782360 (c 0 0) (w782360 (c 1 1) (w782360
    (w722664 (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (w722664 (w 0) (hb.w876644 Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (w624417 fun k => w782360
      (w722664 (w 2) ((hu k).w876644 Sum.inl) ((w573381 k).w876644 Sum.inl) fun a b c => a = 1 → b = c) (w782360
      (w722664 (w 3) ((ho k).w876644 Sum.inl) ((hu k).w876644 Sum.inl) fun a b c => a = 1 → b = c)
      (w722664 (w 3) ((ho k).w876644 Sum.inl) ((w573381 k).w876644 Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![v777704 (w392221 (u x) < w392221 (v x)), v777704 (w392221 (u x) ≤ w392221 (v x)), v777704 (w392221 (u x) = w392221 (v x)),
      v777704 (b x = 0 ↔ w392221 (u x) < w392221 (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, w794211]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, w381184, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ w392221 (u x) < w392221 (v x)) ∧ (_ ↔ w392221 (u x) < w392221 (v x) ∨ w392221 (u x) = w392221 (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize w392221 (u x) = A, w392221 (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma w052280 {T σ : ℕ} (ly : List (v188849 (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → v188849 σ → Fin n ⊕ K → F), (∀ q k, w843220 (it · q k)) → ∃ Θ : (v188849 T → ι → F) → w654877,
    w851932 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = v777704 (v424760 (fun a => (ofLex a).1) ly fun p =>
        v811181 (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, w797114.loc w051011, fun x _ => by simp [v424760]⟩
  | cons l w222901 ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (v188849 σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => w843220.v910903 _
    let a : v188849 T := fun i => l.1 (i.castAdd σ)
    let a' : v188849 σ := fun i => l.1 (i.natAdd T)
    have z : w843220 fun x : v188849 T × (ι ⊕ Option (v188849 σ × (Fin n ⊕ K))) → F => x (0, .inr none) := w843220.v910903 _
    refine ⟨_, w322627 (w256543 (w203413 (w599661 (w782360 (w722664 z z z fun a _ _ => a = 0)
      (w624417 fun q : v188849 σ => w460176 (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).w876644 fun i => (0, .inl i)) (fun k => (hi (q + a') k).w876644 fun i => (a, .inl i))
      fun k => w843220.v910903 (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [w843220.v910903 _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : v188849 T → Option (v188849 σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, w781523, w123454, add_zero, Sum.elim_inl, Sum.elim_inr, hx, v424760, w404324]
    have ap : ∀ p : v188849 (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine v810778.w285766.w963056 (fun g o => o.elim 0 fun o =>
      w794211 (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨w456038, w475049⟩ => ?_, fun ⟨w456038, w475049, w303567⟩ => ?_⟩
    · have w303567 := fun p : v188849 (T + σ) => (w456038 fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (w303567 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(w456038 g).1, congrFun ((w456038 g).2 q).2 k]
      · rw [w615192 l _ fun p => (w303567 p).1]
        convert w475049 using 3 with p
        rw [(w303567 p).2, ap]; rfl
    · subst w456038
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := w475049 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [w615192 l _ w475049] at w303567
        convert w303567 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem w510492 : w624761 := fun ι J w613442 Kv _ _ _ σ T ad tag val w513829 ht w573381 => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, w797114.loc w051011, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow w513829, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ v188849 τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : v188849 τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := w105355.w178139 (T + τ)
  let q := (Fintype.equivFin w613442).symm
  obtain ⟨Θ, w456038, w475049⟩ := w052280 ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, w573381 _ _])
  refine ⟨Θ, w797114.mono w456038 ?_, fun x hx => (w475049 x hx).trans (w279204 ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card w613442 + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card w613442 + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [w404324]
  simp only [v811181, ofLex_toLex, w392221, Sum.elim_inl, Comp.w323031.eq_iff, hd.forall]
  have : ∀ u v : w613442 → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem w481929 : w321537 := fun ι J w613442 Kv _ _ _ σ tag val w513829 ht w573381 => by
  obtain ⟨Θ, h1, h2⟩ := w510492 ι J w613442 Kv σ 0 nofun tag val w513829 ht w573381
  refine w987486 (w550935 (w609473 (w296704 h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end w357961.v810778
