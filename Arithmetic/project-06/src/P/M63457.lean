module

public import P.M17570
public import P.M79427
public import P.M14700

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.v509967

namespace w830890
variable {𝓛 : w412838} {w435135 w253276 w534253 ι κ : Type}

def w657106 (z : Option 𝓛.w536022) : Option 𝓛.w613442 → F := z.elim 0 fun n k => k.elim 1 (𝓛.v775217 n)
def w847494 (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (w687516 𝓛.b c)

lemma w626759 : (𝓛.v775217).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma w350427 : (w657106 (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (w626759 (funext fun k => congrFun h (some k)))

def w752842 (ν : w435135 ≃ w231743 𝓛) : Option w435135 ↪ (Bool ⊕ 𝓛.w613442 → F) where
  toFun o k := k.elim (fun b => cond b (w657106 (o.map fun o => w252960 (ν o)) none) (w219813 ν o))
    fun k => w657106 (o.map fun o => w252960 (ν o)) (some k)
  inj' o o' h := Option.map_injective (w641510.comp ν.injective) (w350427 (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma w799005 (ν : w435135 ≃ w231743 𝓛) : w752842 ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [w689352 (by simp), rfl, rfl]

lemma w981546 [Fintype w253276] [Fintype w534253] (h : card w253276 ≤ 2 ^ card w534253) :
    ∃ w364621 : Option w253276 ↪ (Option w534253 → F), w364621 none = 0 ∧ ∀ t, w364621 (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (w253276 ↪ (w534253 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def w795697 {w268332 : Type} (w809109 : Option w435135 → w268332 → F) (w364621 : Option w253276 → w534253 → F) (z : Option (w435135 ⊕ w253276 × Bool)) :
    w268332 ⊕ w534253 ⊕ Unit → F :=
  Sum.elim (w809109 (z.bind Sum.getLeft?)) (Sum.elim (w364621 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    v777704 ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma w824820 {w268332 : Type} (w809109 : Option w435135 ↪ (w268332 → F)) (w364621 : Option w253276 ↪ (w534253 → F)) :
    (w795697 w809109 w364621).Injective := fun z z' h => by
  have h1 := w809109.injective (funext fun k => congrFun h (.inl k))
  have h2 := w364621.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [w795697, Sum.elim_inr, w381184, w831236] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def w573907 (tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)) (i : v010796 𝓛) : Option w253276 :=
  (v201439 (fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma w476964 [Fintype w253276] {w222901 : 𝓛.w236689 → 𝓛.w046264 → F} {tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)}
    {E : (𝓛.w102026 → F) → w654877} {v : (w435135 → w689164 (𝓛.l + 1)) → w654877} (hw : w305226 E w222901 tg v)
    (h : #{s : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T) :
    w671230 tg (w573907 tg) := by
  let S := fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, w573907 tg i = some t ↔
      ∃ s : 𝓛.w236689 × 𝓛.w812906, tg s.1 s.2 = some (.inr (t, true)) ∧ v857391 S s = Fintype.equivFin _ i := fun i t => by
    simp only [w573907, Option.bind_eq_some_iff (f := fun s : 𝓛.w236689 × 𝓛.w812906 => Option.map _ _), w324936]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (w005459 hw b b').1 (w005459 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : v857391 S (j, s) < card (v010796 𝓛) := by
      refine (w860225 (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype w253276] [Fintype w534253] {ν : w435135 ≃ w231743 𝓛} {w364621 : Option w253276 ↪ (Option w534253 → F)} {w161820 : (ι → F) → Prop}
  {w222901 : (ι → F) → 𝓛.w236689 → 𝓛.w046264 → F} {tg : (ι → F) → 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)}
  {E : (𝓛.w102026 → F) → w654877} {v : (ι → F) → (w435135 → w689164 (𝓛.l + 1)) → w654877} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {w197654 : (ι → F) → v010796 𝓛 → Option w253276}

lemma w401869 (h : w597079 w161820 s a) (c0 : w364621 none = 0) (rk : 𝓛.w236689 × 𝓛.w812906 → (Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit → κ)
    (hk : ∀ x, w161820 x → ∀ p k, a x (rk p k) = w795697 (w752842 ν) w364621 (tg x p.1 p.2) k)
    (h1 : card (𝓛.w236689 × 𝓛.w812906) + card (v010796 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card w534253 + σ + 10 ^ 5 ≤ q) :
    w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (v010796 𝓛)) × Option w534253 =>
      w364621 (w573907 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.w854331 (w523590.v844889 (J := 𝓛.w236689 × 𝓛.w812906) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option w534253) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, w795697, Sum.elim_inr, Sum.elim_inl, w123014, w226660, w573907, Equiv.apply_symm_apply]
    cases v201439 (J := 𝓛.w236689 × 𝓛.w812906) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, w161820 x → w305226 E (w222901 x) (tg x) (v x)) (ho : ∀ x, w161820 x → w671230 (tg x) (w197654 x))
  (c0 : w364621 none = 0) (c1 : ∀ t, w364621 (some t) none = 1) (w723876 : v010796 𝓛 → Option w534253 → κ)
  (hr : ∀ x, w161820 x → ∀ i k, a x (w723876 i k) = w364621 (w197654 x i) k)
include hw ho c0 c1 hr

lemma w118325 (h : w597079 w161820 s a) (k₀ : κ)
    (rk : 𝓛.w236689 × 𝓛.w812906 → (Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit → κ)
    (hk : ∀ x, w161820 x → ∀ p k, a x (rk p k) = w795697 (w752842 ν) w364621 (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.w236689 × 𝓛.w812906) + card (v010796 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card w534253 + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.w236689 × 𝓛.w812906) × Option 𝓛.w613442 =>
      w657106 ((w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.w497969 (D := 𝓛.w236689 × 𝓛.w812906 ⊕ v010796 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (w723876 i.1 k)) fun _ => y (w723876 i.1 none) * v777704 (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (w723876 i.1 none) * w657106 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .v910903 _) ?_ ?_ (w824820 (w752842 ν) w364621) (fun x z => w657106 (z.bind (w585325 ν (w197654 x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (w197654 x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.v910903 _, .const _, .const _, .const _, .v910903 _, (w843220.v910903 _).map (· * _)]
  · rintro (p | i) k
    exacts [.v910903 _, (w843220.v910903 _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, w795697]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (w799005 ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, w795874 (ho x hx)]; cases k <;> rfl
    · rcases e : w197654 x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, w657106]⟩
        rintro (k | k | k) <;> simp [c0, w799005]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, w799005]
        · rw [Option.map_some, Option.bind_some, w872363 (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (w174958 (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma w976879 (h : w597079 w161820 s a) (k₀ : κ) (w398963 : 𝓛.w236689 × 𝓛.w812906 → Option 𝓛.w613442 → κ)
    (hs : ∀ x, w161820 x → ∀ p k, a x (w398963 p k) = w657106 ((w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.w536022 + card (𝓛.w236689 × 𝓛.w812906) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.w536022 × Option (Fin 𝓛.b) =>
      w847494 ((w838232 ν (w197654 x) (w222901 x) (tg x)).w049990 p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.w497969 (D := Option (𝓛.w236689 × 𝓛.w812906)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.w536022) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (w723876 (n.1, r.1) none)) fun _ => 1) *
      w657106 (some n) k)
    (fun y d => d.elim 0 fun p k => y (w398963 p k)) (fun y d => d.elim 0 fun p k => y (w398963 p none) * w847494 (some p.1.2.1) k)
    ?_ ?_ ?_ w350427 (fun x z => w847494 (z.bind (w838232 ν (w197654 x) (w222901 x) (tg x)).w049990))
    (fun x n => (v672741 ν (w197654 x) n).map fun _ => n)
    (fun x d => d.bind fun p => (w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (w843220.v910903 _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .v910903 _]
  · rintro (_ | p) k
    exacts [.const _, (w843220.v910903 _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [v672741, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases w197654 x (g, r.1) <;> simp [c0, c1, w657106]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1 p.2 with _ | n
    · simp [w657106, w847494]
    · simp [w657106, w480376 (ho x hx) (hw x hx) e]
  · rcases e : v672741 ν (w197654 x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := w090811 (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (w545433 (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : v672741 ν (w197654 x) p.1 with _ | z
    · rw [(w005341 (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho w723876 hr in
theorem control (hF : w523590 s fun x => w174955 (w752842 ν) w364621 (w222901 x) (tg x))
    (hc : ∀ x, w161820 x → #{p : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T)
    (h1 : w748890 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card w534253 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    w597079 w161820 (s + N * q ^ 100) fun x (y : v188849 𝓛.T × Option _) =>
      y.2.elim 1 ((w838232 ν (w573907 (tg x)) (w222901 x) (tg x)).v970709 y.1) := by
  have ho := fun x hx => w476964 (hw x hx) (hc x hx)
  have n1 := h1.v135461
  have w570428 := h1.v114596
  have w586492 := (hF.on (w161820 := w161820)).w854331 (g := fun _ (_ : Unit) => 1) (w523590.w061929 Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := w401869 (tg := tg) (ν := ν) (N := 3 * N) (q := q) w586492 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := w118325 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have w731638 := w976879 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (w731638.proj fun y : v188849 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.v333875 (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [w308973.v970709, w657106, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases w308973.src _ _ _ <;> rfl
  · simp only [w308973.v970709, w847494, Option.elim_some, Sum.elim_inr]
    cases w308973.w049990 _ _ <;> rfl

end w830890
end
end w357961.v810778
