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

private lemma w939945 {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma w626759 : (𝓛.v775217).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma w350427 : (w657106 (𝓛 := 𝓛)).Injective := w939945 w626759

def w752842 (ν : w435135 ≃ w231743 𝓛) : Option w435135 ↪ (Bool ⊕ 𝓛.w613442 → F) where
  toFun o k := k.elim (fun b => cond b (w657106 (o.map fun o => w252960 (ν o)) none) (w219813 ν o))
    fun k => w657106 (o.map fun o => w252960 (ν o)) (some k)
  inj' o o' h := Option.map_injective (w641510.comp ν.injective) (w350427 (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma w799005 (ν : w435135 ≃ w231743 𝓛) : w752842 ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [w752842, w657106, w219813]

lemma w981546 [Fintype w253276] [Fintype w534253] (h : card w253276 ≤ 2 ^ card w534253) :
    ∃ w364621 : Option w253276 ↪ (Option w534253 → F), w364621 none = 0 ∧ ∀ t, w364621 (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := w253276) (β := w534253 → F) (by simpa using h)
  exact ⟨⟨_, w939945 e.injective⟩, rfl, fun _ => rfl⟩

def w795697 {w268332 : Type} (w809109 : Option w435135 → w268332 → F) (w364621 : Option w253276 → w534253 → F) (z : Option (w435135 ⊕ w253276 × Bool)) :
    w268332 ⊕ w534253 ⊕ Unit → F :=
  Sum.elim (w809109 (z.bind Sum.getLeft?)) (Sum.elim (w364621 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    v777704 ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma w824820 {w268332 : Type} (w809109 : Option w435135 ↪ (w268332 → F)) (w364621 : Option w253276 ↪ (w534253 → F)) :
    (w795697 w809109 w364621).Injective := by
  intro z z' h
  have h1 := w809109.injective (funext fun k => congrFun h (.inl k))
  have h2 := w364621.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [w795697, w077934]
  cases b <;> cases b' <;> simp_all

def w573907 (tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)) (i : v010796 𝓛) : Option w253276 :=
  (v201439 (fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma w476964 [Fintype w253276] {w222901 : 𝓛.w236689 → 𝓛.w046264 → F} {tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)}
    {E : (𝓛.w102026 → F) → w654877} {v : (w435135 → w689164 (𝓛.l + 1)) → w654877} (hw : w305226 E w222901 tg v)
    (h : #{s : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T) :
    w671230 tg (w573907 tg) := by
  have key : ∀ i t, w573907 tg i = some t ↔ ∃ p : 𝓛.w236689 × 𝓛.w812906, tg p.1 p.2 = some (.inr (t, true)) ∧
      v857391 (fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [w573907, Option.bind_eq_some_iff, w324936]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := w005459 hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.w236689 × 𝓛.w812906 | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (v010796 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [v010796, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (w860225 (S := fun s : 𝓛.w236689 × 𝓛.w812906 =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype w253276] [Fintype w534253] {ν : w435135 ≃ w231743 𝓛} {w364621 : Option w253276 ↪ (Option w534253 → F)} {w161820 : (ι → F) → Prop}
  {w222901 : (ι → F) → 𝓛.w236689 → 𝓛.w046264 → F} {tg : (ι → F) → 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)}
  {E : (𝓛.w102026 → F) → w654877} {v : (ι → F) → (w435135 → w689164 (𝓛.l + 1)) → w654877} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {w197654 : (ι → F) → v010796 𝓛 → Option w253276}

lemma w401869 (h : w597079 w161820 s a) (c0 : w364621 none = 0) (rk : 𝓛.w236689 × 𝓛.w812906 → (Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit → κ)
    (hk : ∀ x, w161820 x → ∀ p k, a x (rk p k) = w795697 (w752842 ν) w364621 (tg x p.1 p.2) k)
    (h1 : card (𝓛.w236689 × 𝓛.w812906) + card (v010796 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card w534253 + σ + 10 ^ 5 ≤ q) :
    w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (v010796 𝓛)) × Option w534253 =>
      w364621 (w573907 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.w854331 ((w523590.v844889 (n := card (v010796 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact w123014 _
  rw [hS, w226660]
  simp only [w573907, Equiv.apply_symm_apply, hk x hx]
  cases v201439 (fun s : 𝓛.w236689 × 𝓛.w812906 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [w795697, c0]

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
  refine h.w497969 (D := 𝓛.w236689 × 𝓛.w812906 ⊕ v010796 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (w723876 i.1 w)) fun _ => cond i.2 (y (w723876 i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (w723876 i.1 none) * w657106 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => w843220.v910903 _) ?_ ?_ (w824820 (w752842 ν) w364621) (fun x z k => w657106 (z.bind (w585325 ν (w197654 x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (w197654 x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact w843220.v910903 _ | exact w843220.const _ | exact (w843220.v910903 (w723876 i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [w843220.v910903 _, (w843220.v910903 _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [w795697, hk x hx, e, c0, w752842, w657106, w795874 (ho x hx)]
    · rcases e : w197654 x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [w795697, hr x hx, e, c0, w657106, w799005]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [w795697, hr x hx, e, c1, w799005, w872363 (ho x hx) e, w077934]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (w174958 (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma w976879 (h : w597079 w161820 s a) (k₀ : κ) (w398963 : 𝓛.w236689 × 𝓛.w812906 → Option 𝓛.w613442 → κ)
    (hs : ∀ x, w161820 x → ∀ p k, a x (w398963 p k) = w657106 ((w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.w536022 + card (𝓛.w236689 × 𝓛.w812906) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.w536022 × Option (Fin 𝓛.b) =>
      w847494 ((w838232 ν (w197654 x) (w222901 x) (tg x)).w049990 p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.w497969 (Q := 𝓛.w536022) (D := Option (𝓛.w236689 × 𝓛.w812906))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (w723876 (n.1, r.1) none)) fun _ => 1) * w657106 (some n) k)
    (fun y d k => d.elim 0 fun p => y (w398963 p k)) (fun y d k => d.elim 0 fun p => y (w398963 p none) * w847494 (some p.1.2.1) k)
    ?_ ?_ ?_ w350427 (fun x z k => w847494 (z.bind (w838232 ν (w197654 x) (w222901 x) (tg x)).w049990) k)
    (fun x n => if v672741 ν (w197654 x) n = none then none else some n)
    (fun x d => d.bind fun p => (w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact w843220.const _ | exact (w843220.v910903 (w723876 (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [w843220.const _, w843220.v910903 _]
  · rintro (_ | p) k
    exacts [w843220.const _, (w843220.v910903 (w398963 p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [v672741]
    · funext k
      rcases e : w197654 x (g, r) with _ | t <;> simp [v672741, hr x hx, e, c0, c1, w657106]
    · simp [v672741]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [w657106, w847494]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (w838232 ν (w197654 x) (w222901 x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, w657106, w847494]
      · simp [hs x hx, e, w657106, w847494, w480376 (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : v672741 ν (w197654 x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := w090811 (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (w545433 (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : v672741 ν (w197654 x) n = none
      · simp [hn, (w005341 (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho w723876 hr in
theorem control (hF : w523590 s fun x => w174955 (w752842 ν) w364621 (w222901 x) (tg x))
    (hc : ∀ x, w161820 x → #{p : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T)
    (h1 : w748890 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card w534253 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    w597079 w161820 (s + N * q ^ 100) fun x (y : v188849 𝓛.T × Option _) =>
      y.2.elim 1 ((w838232 ν (w573907 (tg x)) (w222901 x) (tg x)).v970709 y.1) := by
  have hs := h1.v135461
  have hn := h1.v114596
  have ho : ∀ x, w161820 x → w671230 (tg x) (w573907 (tg x)) := fun x hx => w476964 (hw x hx) (hc x hx)
  have h0 := hF.on.w854331 (w161820 := w161820) (w523590.w061929 (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := w401869 (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := w118325 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := w976879 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.v333875 (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, w244205⟩⟩ | ⟨u, w091031⟩ <;> try rfl
  · rcases e : (w838232 ν (w573907 (tg x)) (w222901 x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [w308973.v970709, w657106, e]
  · rcases e : (w838232 ν (w573907 (tg x)) (w222901 x) (tg x)).w049990 (g, u) with _ | n <;> simp [w308973.v970709, w847494, e]

end w830890
end
end w357961.v810778
