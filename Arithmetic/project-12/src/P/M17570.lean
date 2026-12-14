module

public import P.M36468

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
variable {𝓛 : w412838} {w435135 w253276 : Type}

abbrev w231743 (𝓛 : w412838) := v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685)
abbrev v010796 (𝓛 : w412838) := v188849 𝓛.T × Fin 𝓛.w816339

structure w671230 {w236689 w812906 I : Type} (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (w197654 : I → Option w253276) : Prop where
  inj : ∀ i i' t, w197654 i = some t → w197654 i' = some t → i = i'
  used : ∀ t, (∃ i, w197654 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : w435135 ≃ w231743 𝓛) (w197654 : v010796 𝓛 → Option w253276)
def v672741 (n : 𝓛.w536022) : Option (w435135 ⊕ w253276 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (w197654 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def w585325 (z : w435135 ⊕ w253276 × Bool) : Option 𝓛.w536022 :=
  if h : ∃ n, v672741 ν w197654 n = some z then some h.choose else none
def w838232 (w222901 : 𝓛.w236689 → 𝓛.w046264 → F) (tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)) : w308973 𝓛 :=
  ⟨w222901, fun j s => (tg j s).bind (w585325 ν w197654)⟩
def w219813 (o : Option w435135) : F := v777704 (∃ w : v188849 𝓛.T × 𝓛.w376745, o = some (ν.symm (w.1, .inl w.2)))
def w252960 (o : w231743 𝓛) : 𝓛.w536022 := (o.1, o.2.map id .inr)

lemma w048166 (o : w435135) : v672741 ν w197654 (w252960 (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [v672741, w252960]
lemma w641510 : (w252960 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [w252960]

variable {ν w197654} {w222901 : 𝓛.w236689 → 𝓛.w046264 → F} {tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)} (ho : w671230 tg w197654)
include ho

lemma w442622 {n n' z} (h : v672741 ν w197654 n = some z) (h' : v672741 ν w197654 n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : v672741 ν w197654 n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [v672741, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : w197654 (g, r) with _ | t <;> rcases e' : w197654 (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma w813299 {z n} : w585325 ν w197654 z = some n ↔ v672741 ν w197654 n = some z := by
  unfold w585325
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (w442622 ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma w545433 {j s n} : (w838232 ν w197654 w222901 tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ v672741 ν w197654 n = some z := by
  simp only [w838232, Option.bind_eq_some_iff, w813299 ho]

lemma w795874 (o : w435135) : w585325 ν w197654 (.inl o) = some (w252960 (ν o)) := (w813299 ho).2 (w048166 ..)
lemma w872363 {i t} (h : w197654 i = some t) (b) :
    w585325 ν w197654 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (w813299 ho).2 (by simp [v672741, h])

variable [Fintype w253276] {E : (𝓛.w102026 → F) → w654877} {v : (w435135 → w689164 (𝓛.l + 1)) → w654877} (hw : w305226 E w222901 tg v)
include hw

omit ho in
lemma w005459 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma w174958 (t b) : (∃ i, w197654 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma w090811 {n z} (h : v672741 ν w197654 n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (w174958 ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [v672741] at h
    exact ⟨_, h.1⟩

lemma w480376 {j s n} (h : (w838232 ν w197654 w222901 tg).src j s = some n) :
    (w838232 ν w197654 w222901 tg).w049990 n = some j.2.1 := by
  have e : ∃ p : 𝓛.w236689 × 𝓛.w812906, (w838232 ν w197654 w222901 tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (w545433 ho).1 h
  obtain ⟨z', a', b'⟩ := (w545433 ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [w308973.w049990, dite_eq_left e, (w005459 hw a a').1]

lemma w005341 {n} : (w838232 ν w197654 w222901 tg).w049990 n = none ↔ v672741 ν w197654 n = none := by
  rcases e : v672741 ν w197654 n with _ | z
  · simp [w308973.w049990, w545433 ho, e]
  · obtain ⟨j, s, h⟩ := w090811 ho hw e
    simp [w480376 ho hw ((w545433 ho).2 ⟨z, h, e⟩)]

lemma w176612 {n c} (h : (w838232 ν w197654 w222901 tg).w049990 n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = v672741 ν w197654 n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (w005341 (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := w090811 ho hw e
  exact ⟨j, s, Option.some.inj ((w480376 ho hw ((w545433 ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma w030053 : ∑ p, wt (fun s => w219813 ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => w219813 ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.w236689 × 𝓛.w812906 | w219813 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.w236689)]
  have k : ∀ p : 𝓛.w236689 × 𝓛.w812906, ∃ w : Option (v188849 𝓛.T × 𝓛.w376745), w219813 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : w219813 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := w831236.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (w005459 hw b b').1 (w005459 hw b b').2

lemma w985636 (c) : #{o : v188849 𝓛.T × 𝓛.w376745 | (w838232 ν w197654 w222901 tg).w049990 (o.1, .inl o.2) = some c} ≤
    ∑ a : v188849 𝓛.T × 𝓛.w464435, wt fun s => w219813 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : v188849 𝓛.T × 𝓛.w464435, wt (fun s => w219813 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (v188849 𝓛.T × 𝓛.w464435) × 𝓛.w812906 | w219813 ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := v188849 𝓛.T × 𝓛.w464435)]
  rw [e, ← card_image_of_injective _ (f := fun o : v188849 𝓛.T × 𝓛.w376745 =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (w435135 ⊕ w253276 × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := w176612 ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact w831236.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma w435554 (h4 : card 𝓛.w812906 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : v188849 𝓛.T × 𝓛.w464435, wt (fun s => w219813 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => w219813 ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.w812906) :
    (w838232 ν w197654 w222901 tg).v364617 := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (w545433 ho).1 h
    obtain ⟨z', a', b'⟩ := (w545433 ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact w005459 hw a a'
  · simp [w005341 ho hw, v672741]
  · simp [w005341 ho hw, v672741]
  · simp [w005341 ho hw, v672741]
  · refine (w985636 ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := w030053 (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma w679380 (w : w231743 𝓛 → w689164 (𝓛.l + 1)) : (w838232 ν w197654 w222901 tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, w197654 i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (w174958 ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (w174958 ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : v010796 𝓛, (w838232 ν w197654 w222901 tg).w049990 (i.1, .inr (.inl (i.2, false))) = none ↔ w197654 i = none :=
    fun i => by simp [w005341 ho hw, v672741]
  rw [hw.2.2, w308973.val]
  simp only [un, cn]
  refine (w354934 (fun y i => (w197654 i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [w838232]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, w795874 ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (w174958 ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, w872363 ho hi]
      simp [hi]
  · by_cases q : ∃ i, w197654 i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, w197654 i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : w197654 i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, w197654 i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end w830890
end
end w357961.v810778
